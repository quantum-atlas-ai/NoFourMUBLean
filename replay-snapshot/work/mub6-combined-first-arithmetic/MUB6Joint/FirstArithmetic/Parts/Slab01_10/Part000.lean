import MUB6Joint.FirstArithmetic.Parts.Slab01_10.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_1.v).add T2_10.v).add v.v) T1_1 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([21, 7575825321397622, 7751652986301322, 0, 0, 0, 0, 0, 2867306430288706718, 3290776736505159150, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix12 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([21, 0, 0, 0, 0, 0, 2177606688900713678, 0, 0, 3501944602527538342, 3451798892302048218, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix24 = some suffix35 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 0, 0, 0, 0, 0, 2479442708656335202, 13, 9, 3154463683650374178] ++ tail) = some tail from by
      intro tail
      rfl) suffix35
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix35 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 2651783142941819978, 2589278445295812614, 0, 0, 2732350976041500678, 0, 0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix45 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3860650539348919814, 0, 0, 1974020377158423938, 13, 13, 13, 3253833144614906850, 2696634294304194566, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix56 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4375029210130288790, 2875733086844777954, 0, 0, 4212994313269470306, 13, 3835087768848704430, 4608598786080335786, 4608154806918743402, 3663687100032854010, 3789611968041027090, 4564311334344089606, 4114715565998523698, 4195762767705465014, 0, 0, 13, 3353765558840919046, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix75 = some suffix102 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 13, 13, 0, 0, 5, 2434240409577191050, 5, 2434293143261148722, 2460409838954345538, 3729644603435550766, 0, 5, 0, 5, 13, 2956139465585717942, 13, 2866647444525936870, 0, 0, 0, 2534189591195890478, 0, 3979362424513454086, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix102
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_10.v).add T3_7.v).add v.v) T1_1 T2_10 T3_7 v L5

noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_7.v).add T4_0.v).add v.v) T1_1 T2_10 T3_7 T4_0 v

theorem ok_root_7_0_0 : run_root_7_0 T5_0 suffix102 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_0 ([0, 2308746163395753986, 3925063002078829394, 0, 13, 13, 3065763879212517666, 2570900084910639394, 13, 13, 2831005526840155130, 0, 2760139227880336646, 1977075956314229894, 2111279221184966062, 2227918427063323902, 1733133797573381414, 1561733479465775102, 954459989065097214, 13, 13, 2389273957706513470, 1849334583991872410] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_7_0_1 : run_root_7_0 T5_1 suffix125 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_1 ([2777164067271801114] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_7_0_2 : run_root_7_0 T5_2 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_7_0_3 : run_root_7_0 T5_3 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_7_0_4 : run_root_7_0 T5_4 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_7_0_5 : run_root_7_0 T5_5 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_7_0_6 : run_root_7_0 T5_6 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_7_0_7 : run_root_7_0 T5_7 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_7_0_8 : run_root_7_0 T5_8 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_7_0_9 : run_root_7_0 T5_9 suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_7_0_10 : run_root_7_0 T5_10 suffix126 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_7_0_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_10.l T3_7.l T4_0.l T5_11.l suffix128 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_10.l T3_7.l T4_0.l T5_11.l ([1578126815975700146] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_7_0_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_10.l T3_7.l T4_0.l T5_11.r suffix129 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_10.l T3_7.l T4_0.l T5_11.r ([1289873040036843518] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_7_0_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_10.l T3_7.l T4_0.r T5_11.l suffix130 = some suffix131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_10.l T3_7.l T4_0.r T5_11.l ([1105433556068333322] ++ tail) = some tail from by
      intro tail
      rfl) suffix131
  | decide +kernel

theorem ok_root_7_0_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_10.l T3_7.l T4_0.r T5_11.r suffix131 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_10.l T3_7.l T4_0.r T5_11.r ([7727523538390934] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_10.l T3_7.r T4_0.l T5_11.l suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_10.l T3_7.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_10.l T3_7.r T4_0.l T5_11.r suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_10.l T3_7.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_10.l T3_7.r T4_0.r T5_11.l suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_10.l T3_7.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_10.l T3_7.r T4_0.r T5_11.r suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_10.l T3_7.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_10.r T3_7.l T4_0.l T5_11.l suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_10.r T3_7.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_10.r T3_7.l T4_0.l T5_11.r suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_10.r T3_7.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_10.r T3_7.l T4_0.r T5_11.l suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_10.r T3_7.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_10.r T3_7.l T4_0.r T5_11.r suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_10.r T3_7.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_10.r T3_7.r T4_0.l T5_11.l suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.l T2_10.r T3_7.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_10.r T3_7.r T4_0.l T5_11.r suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.l T2_10.r T3_7.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_10.r T3_7.r T4_0.r T5_11.l suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.l T2_10.r T3_7.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_10.r T3_7.r T4_0.r T5_11.r suffix132 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.l T2_10.r T3_7.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_7_0_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_10.l T3_7.l T4_0.l T5_11.l suffix132 = some suffix139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_10.l T3_7.l T4_0.l T5_11.l ([0, 5, 5, 5, 5, 17, 2126427606688462322] ++ tail) = some tail from by
      intro tail
      rfl) suffix139
  | decide +kernel

theorem ok_root_7_0_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_10.l T3_7.l T4_0.l T5_11.r suffix139 = some suffix225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_10.l T3_7.l T4_0.l T5_11.r ([0, 5, 5, 2848307889414600634, 5, 5, 2145237398156474314, 2542081183169116402, 5, 13, 5, 5, 5, 3289062806443259626, 2784475574985291010, 3199412695929451994, 2720955164134471450, 3108822527611238474, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2883243072001406282, 5, 2675928281529710346, 2288434253727266450, 2540943395153508066, 17, 5, 5, 5, 17, 5, 5, 5, 0, 5, 5, 13, 5, 9, 2559612672324614418, 2821445457920121274, 5, 5, 13, 5, 5, 13, 3243763820362987034, 13, 3307042655992542594, 13, 2955516143705520002, 3235275392365172786, 2910699877975455594, 3298738851332954186, 5, 5, 13, 5, 13, 2658304536107546714, 13, 5, 13, 5, 5, 5, 2613618902474684954] ++ tail) = some tail from by
      intro tail
      rfl) suffix225
  | decide +kernel

theorem ok_root_7_0_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_10.l T3_7.l T4_0.r T5_11.l suffix225 = some suffix234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_10.l T3_7.l T4_0.r T5_11.l ([0, 5, 5, 5, 2252945747261518854, 1830003043718918918, 1676393039557293434, 735602469999998186, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix234
  | decide +kernel

theorem ok_root_7_0_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.r T2_10.l T3_7.l T4_0.r T5_11.r suffix234 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.r T2_10.l T3_7.l T4_0.r T5_11.r ([0, 5, 13, 5, 13, 236611751292959870, 2128286162773604610, 655600955236022282, 1107274185458956826, 5, 13, 5, 1686800539540519794, 13, 0, 5, 5, 5, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 13, 5, 13, 5, 3279801174143791718, 5, 3415313199874920454, 5, 5, 5, 5, 3127987742462440586, 2173119850883314238, 2696468711236260986, 0, 5, 5, 5, 483, 5, 1955884392958130338, 1244091712863729722, 483, 5, 5, 5, 5, 5, 5, 5, 5, 2441679520575517882, 483, 483, 483, 2027322241145894506, 483, 483, 483, 5, 5, 5, 1312196930163439466, 5, 495, 1140016212256749450, 483, 0, 2857254095343843234, 13, 2723165306741585922, 13, 2316831433940662722, 2722937556897634962, 1759343167091170210, 2535109089330678974, 13, 13, 13, 13, 1920329562600766290, 13, 710047365418950654, 13, 483, 13, 483, 13, 483, 3461738456558229690, 483, 3210763074493606242, 3118092781864613410, 13, 13, 13, 495, 13, 483, 13, 0, 5, 1182530358353065674, 5, 80778928413394882, 294126843844360442, 8164133555370158, 7992782163733378, 5, 5, 5, 6985775198465198, 21, 1676471904761803398, 483, 790040692724896022, 1804989667185869758, 573055386773353986, 483, 6608437646386898, 152758225640704074, 5, 1479556009439503658, 5, 1435320689557628690, 5478336889075794, 483, 21, 242170511211350706, 0, 2192712065236773042, 13, 1850790338283030818, 13, 918730283654909358, 2130198394756885606, 990787999401913430, 17, 13, 13, 431927756496744302, 13, 468361174846332526, 483, 13, 2499238316622165506, 13, 483, 2661623048604457362, 1697853004336167242, 2346371212839950754, 13, 13, 13, 483, 13, 1247360765741390666, 13, 5, 13, 1596429473157215674, 13, 455765784006753146, 1654852967627905990, 6896806247512506, 1552475241448737434] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_7_0_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_10.l T3_7.r T4_0.l T5_11.l suffix408 = some suffix411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_10.l T3_7.r T4_0.l T5_11.l ([0, 2108000225107900338, 1639968864483669874] ++ tail) = some tail from by
      intro tail
      rfl) suffix411
  | decide +kernel

theorem ok_root_7_0_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_10.l T3_7.r T4_0.l T5_11.r suffix411 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_10.l T3_7.r T4_0.l T5_11.r ([0, 1712953818511046906, 2163867316154907146, 2432681219381524602, 2820645442952190362, 0, 5, 5, 5, 1937685611108366738, 1460036195164617202, 1658594547271031450, 5, 5, 5, 1, 2207290467047962578, 2405721331606747202, 1964175290745747426, 2171657304909281394, 1955106664541583586, 2126515965637163378, 1612912343648303418, 1784374412611418642, 5, 5, 5, 1928278069982787882, 5, 1937206353130944994, 1387573964179503562, 1513973592839158458, 0, 9, 2217462503644486178, 9, 9, 1, 1937984102611229514, 2298922425338272682, 1, 2649315606922180826, 2839046895324125522, 2487441012545116474, 2767349726351555018, 2352245311901678034, 2118313175026244210, 9, 2468964767880968562, 2748745989610060322, 2216960954803943986, 2605026299302525714, 1, 1, 1793746069880626098, 2199781927172766698, 1352226786347317850, 2064674299128929018, 5, 2577094117477579666, 1532013470055135818, 2064153878764452958, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_7_0_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_10.l T3_7.r T4_0.r T5_11.l suffix475 = some suffix478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_10.l T3_7.r T4_0.r T5_11.l ([0, 816162024017885042, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix478
  | decide +kernel

theorem ok_root_7_0_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.r T2_10.l T3_7.r T4_0.r T5_11.r suffix478 = some suffix583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.r T2_10.l T3_7.r T4_0.r T5_11.r ([0, 961283595085805922, 1425918748459506458, 8572897361935654, 736752699424374214, 0, 1352028823251581258, 1478529572512201322, 21, 501670674394250342, 21, 1131919733012822970, 114572483171532294, 5, 1104563497695443826, 6160023331569110, 519157504932838734, 1567946561919383586, 491, 834000706431088834, 483, 1059066509789231610, 1163110880733215578, 5417977511869322, 6327934482087382, 1270524174393145594, 495, 302329531417492010, 495, 707592139277597394, 653935713573665958, 6274622080187878, 0, 1884574217189972762, 2281506152563874698, 1200792007504715094, 1886143177332051406, 1578408865063738370, 853988877414518358, 1361962905850690854, 1939240930300337542, 439656801666998270, 1372828980371337214, 1, 1, 277492649192828926, 491, 2650924218202426074, 483, 2364385977643748798, 1704430515562716098, 2173472769993042950, 755182304366210838, 1634311266033766198, 491, 2317665958970514790, 491, 1751640775740624790, 1069167743967206942, 1750134035653176894, 340639612481671166, 1219733441241329662, 0, 7153827546311966, 21, 5958319893543346, 483, 8107458234166242, 7294745917345142, 21, 495, 21, 21, 0, 251802843770564606, 1463666267873709774, 234183892902313742, 179314928360755198, 161299560258097150, 1062731157458800638, 483, 1995090887348911182, 945752458779827310, 17, 224834418333773822, 1373594683787886262, 297234631718305526, 483, 1553737634911198726, 432341689609338446, 1490687386848443654, 116334319669121022, 954706760303116286, 21, 1017801093423308462, 6433359235947482, 926274955122716126, 8661653936762518, 113876275310885890, 808739186683764622, 7082670389816226, 53467059108417382, 21, 268458220696875006, 8080580093865718] ++ tail) = some tail from by
      intro tail
      rfl) suffix583
  | decide +kernel

theorem ok_root_7_0_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_10.r T3_7.l T4_0.l T5_11.l suffix583 = some suffix583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_10.r T3_7.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix583
  | decide +kernel

theorem ok_root_7_0_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_10.r T3_7.l T4_0.l T5_11.r suffix583 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_10.r T3_7.l T4_0.l T5_11.r ([2118116858618968826] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_7_0_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_10.r T3_7.l T4_0.r T5_11.l suffix584 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_10.r T3_7.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_7_0_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.r T2_10.r T3_7.l T4_0.r T5_11.r suffix584 = some suffix585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_1.r T2_10.r T3_7.l T4_0.r T5_11.r ([1614470327738300610] ++ tail) = some tail from by
      intro tail
      rfl) suffix585
  | decide +kernel

theorem ok_root_7_0_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_10.r T3_7.r T4_0.l T5_11.l suffix585 = some suffix585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_1.r T2_10.r T3_7.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix585
  | decide +kernel

theorem ok_root_7_0_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_10.r T3_7.r T4_0.l T5_11.r suffix585 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_1.r T2_10.r T3_7.r T4_0.l T5_11.r ([1235218298417708494] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_7_0_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_10.r T3_7.r T4_0.r T5_11.l suffix586 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_1.r T2_10.r T3_7.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_7_0_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.r T2_10.r T3_7.r T4_0.r T5_11.r suffix586 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_10.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_1.r T2_10.r T3_7.r T4_0.r T5_11.r ([7002435704503290] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_0_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_10.v).add T3_7.v).add T4_0.v).add T5_11.v) T1_1 T2_10 T3_7 T4_0 T5_11 suffix127 = some suffix587 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_1 T2_10 T3_7 T4_0 T5_11 suffix128 = some suffix587
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix130)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix129)
            · exact ok_root_7_0_11_b0
            · exact ok_root_7_0_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix131)
            · exact ok_root_7_0_11_b2
            · exact ok_root_7_0_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
            · exact ok_root_7_0_11_b4
            · exact ok_root_7_0_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
            · exact ok_root_7_0_11_b6
            · exact ok_root_7_0_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
            · exact ok_root_7_0_11_b8
            · exact ok_root_7_0_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
            · exact ok_root_7_0_11_b10
            · exact ok_root_7_0_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
            · exact ok_root_7_0_11_b12
            · exact ok_root_7_0_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
            · exact ok_root_7_0_11_b14
            · exact ok_root_7_0_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix583)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix408)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix225)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix139)
            · exact ok_root_7_0_11_b16
            · exact ok_root_7_0_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix234)
            · exact ok_root_7_0_11_b18
            · exact ok_root_7_0_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix475)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix411)
            · exact ok_root_7_0_11_b20
            · exact ok_root_7_0_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix478)
            · exact ok_root_7_0_11_b22
            · exact ok_root_7_0_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix585)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix584)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix583)
            · exact ok_root_7_0_11_b24
            · exact ok_root_7_0_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix584)
            · exact ok_root_7_0_11_b26
            · exact ok_root_7_0_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix586)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix585)
            · exact ok_root_7_0_11_b28
            · exact ok_root_7_0_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix586)
            · exact ok_root_7_0_11_b30
            · exact ok_root_7_0_11_b31

theorem ok_root_7_0 : run_root_7 T4_0 suffix102 = some suffix587 := by
  have h12 : allH [] run_root_7_0 suffix587 = some suffix587 := rfl
  have h11 := prepend (f := run_root_7_0) ok_root_7_0_11 h12
  have h10 := prepend (f := run_root_7_0) ok_root_7_0_10 h11
  have h9 := prepend (f := run_root_7_0) ok_root_7_0_9 h10
  have h8 := prepend (f := run_root_7_0) ok_root_7_0_8 h9
  have h7 := prepend (f := run_root_7_0) ok_root_7_0_7 h8
  have h6 := prepend (f := run_root_7_0) ok_root_7_0_6 h7
  have h5 := prepend (f := run_root_7_0) ok_root_7_0_5 h6
  have h4 := prepend (f := run_root_7_0) ok_root_7_0_4 h5
  have h3 := prepend (f := run_root_7_0) ok_root_7_0_3 h4
  have h2 := prepend (f := run_root_7_0) ok_root_7_0_2 h3
  have h1 := prepend (f := run_root_7_0) ok_root_7_0_1 h2
  have h0 := prepend (f := run_root_7_0) ok_root_7_0_0 h1
  exact h0

theorem ok_root_7_1 : run_root_7 T4_1 suffix587 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0, 2147385798539200442, 0, 21, 0, 7302942184060402, 0, 1210892164259049502, 13, 8379476528588362, 1211464072958347306, 1053292565208705762, 0, 21, 405320564124220290, 8844909499252214] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix603 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix603 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix603 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix603 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix603 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix603 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix603 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix603 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix603 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix603 = some suffix609 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([0, 0, 0, 17, 3341887828677098458, 3008833704223693910] ++ tail) = some tail from by
      intro tail
      rfl) suffix609
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix102 = some suffix609 := by
  have h12 : allH [] run_root_7 suffix609 = some suffix609 := rfl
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

theorem ok_root_8 : run_root T3_8 suffix609 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 7505851815336482, 0, 7075939974923306, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix616 = some suffix620 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([2273919548100635570, 0, 1787927110956329522, 1977078853625535290] ++ tail) = some tail from by
      intro tail
      rfl) suffix620
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix620 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([2310343006132358486, 2481410672710131374, 2058142204853869354] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix623 = some suffix626 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([8274891080379806, 2363603868837707774, 2471937289324863382] ++ tail) = some tail from by
      intro tail
      rfl) suffix626
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_1.v).add T2_10.v) T1_1 T2_10 L3 L4 L5 suffix0 = some suffix626 := by
  have h12 : allH [] run_root suffix626 = some suffix626 := rfl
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


end MUB6Joint.Seed0Native.Slab01_10
