import MUB6Joint.FirstArithmetic.Parts.Slab10_05.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_10.v).add T2_5.v).add v.v) T1_10 T2_5 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_5.v).add T3_0.v).add v.v) T1_10 T2_5 T3_0 v L5

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_1 : run_root_0 T4_1 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix1 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([2107691706025102306] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix2 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

noncomputable def run_root_0_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_0.v).add T4_8.v).add v.v) T1_10 T2_5 T3_0 T4_8 v

theorem ok_root_0_8_0 : run_root_0_8 T5_0 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_1 : run_root_0_8 T5_1 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_2 : run_root_0_8 T5_2 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_3 : run_root_0_8 T5_3 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_4 : run_root_0_8 T5_4 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_5 : run_root_0_8 T5_5 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_6 : run_root_0_8 T5_6 suffix4 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_8_7 : run_root_0_8 T5_7 suffix4 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_0_8_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.l T4_8.l T5_8.l suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.l T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_0_8_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.l T4_8.l T5_8.r suffix6 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.l T4_8.l T5_8.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_0_8_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.l T4_8.r T5_8.l suffix7 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.l T4_8.r T5_8.l ([2407995218761097222] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_0_8_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.l T4_8.r T5_8.r suffix8 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.l T4_8.r T5_8.r ([0, 2695803417524097030, 3645860873462878358, 2542981003459252230, 5, 1, 3862279476869349382, 2831210794376929286, 4610098079474487750] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_0_8_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.r T4_8.l T5_8.l suffix17 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_0_8_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.r T4_8.l T5_8.r suffix17 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_0_8_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.r T4_8.r T5_8.l suffix17 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_0.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_0_8_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.r T4_8.r T5_8.r suffix17 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_0.r T4_8.r T5_8.r ([0, 1, 4222699532038980326] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_0_8_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.l T4_8.l T5_8.l suffix20 = some suffix21 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.l T4_8.l T5_8.l ([2758105362952380422] ++ tail) = some tail from by
      intro tail
      rfl) suffix21
  | decide +kernel

theorem ok_root_0_8_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.l T4_8.l T5_8.r suffix21 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.l T4_8.l T5_8.r ([0, 2758193530216751110, 3527825187050602558, 1, 21, 2784423265020354950, 3643796923315167974, 2974005131125112838, 4328642454806503430] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_0_8_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.l T4_8.r T5_8.l suffix30 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.l T4_8.r T5_8.l ([0, 2209053837834665990, 1785847994144497670, 2128279443676864518, 2145229301268521182, 1640817900960539014, 2334811175753515014, 1983469338814275590, 2811335885510418438] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_0_8_8_b11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.l suffix40 = some suffix41 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.l ([2731154864252026886] ++ tail) = some tail from by
      intro tail
      rfl) suffix41
  | decide +kernel

theorem ok_root_0_8_8_b11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.r suffix41 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.r ([4446045966029557838] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_0_8_8_b11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.l suffix42 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.l ([2532997644574543878] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

theorem ok_root_0_8_8_b11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.r suffix43 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.r ([3824914588403504914] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_0_8_8_b11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.l suffix44 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.l ([0, 1, 1, 1, 2830330537445359622, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_0_8_8_b11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.r suffix51 = some suffix63 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.r ([0, 21, 3978414658248294406, 21, 21, 21, 4383149204866662406, 21, 21, 4176598566290759686, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix63
  | decide +kernel

theorem ok_root_0_8_8_b11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.l suffix63 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.l ([0, 1, 2911536682141933574, 2146215077086650374, 3073508832103444566, 1, 1, 3118913404721266694, 2182111438957223942, 2947248768419446790, 2037943933926375430, 3100073033173291182, 1, 2983646369469997062, 2191303286993289222, 3407328953153503238, 1, 3536578582549102598, 13, 3671418857040454086, 1, 1, 3815942564781907974] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_0_8_8_b11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.r suffix86 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.r ([0, 4608550114276766078, 4608320581464631434, 4239237446359422546, 4545213269153782642, 4609085781986820166, 21, 4608927889463362626, 4239447190073510338, 4608035147597767526, 4607981644011776458, 4571830917408806842, 4472873882311961678, 4608663178613006838, 4608398908322998410, 4608496502906611138, 4203189454118062730, 4608409023423243466, 4607683372571255866, 21, 4607569349137373010, 4607674240023612282, 4608175360656417542, 4608070116144145882, 4518015204069313082] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_0_8_8_b11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.l suffix111 = some suffix112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.l ([3431750908283441846] ++ tail) = some tail from by
      intro tail
      rfl) suffix112
  | decide +kernel

theorem ok_root_0_8_8_b11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.r suffix112 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.r ([0, 3796542534236156774, 4165837276998412378, 3715478058141472394, 4120801542230817458, 4391017302722256902, 4607251200404612906, 4255909729660986418, 4598182780073257458, 17, 17, 17, 17, 3958671205294203954, 4318958933564786954, 3868599564329723674, 4264916029615647530, 4237895339322221826, 21, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_0_8_8_b11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.l suffix134 = some suffix156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.l ([0, 1947124428660675278, 2684734715998655642, 2549758667884902290, 1974392110871552198, 2973009072716665118, 1785091882566455774, 2747987420082836858, 17, 17, 17, 1911016106027893262, 2945362608599892910, 1694641486220608342, 2765218957782308690, 2613243954624471046, 3616548829719835166, 13, 17, 17, 13, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix156
  | decide +kernel

theorem ok_root_0_8_8_b11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.r suffix156 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.r ([0, 3625406339905345922, 4075765777432042726, 3422937895944592354, 5, 4111794893017020410, 4517118273993600142, 3958672797055974242, 4436053729288650494, 17, 17, 17, 17, 3769520676907846090, 4210873082763005214, 3661434560208456774, 4147822919488376582, 4156830777462507410, 4427046358957083458, 4075766181276670458, 4391017741940620582, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

theorem ok_root_0_8_8_b11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.l suffix181 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.l ([0, 1, 2821146952675450886, 2217990315990695942, 2911034588004491270, 1, 1, 2956457122271477766, 2262841242283311110, 2946807757395296262, 2163674347324325894, 3081542324579672070, 1, 2983267150202904582, 2290073825668898822, 3109174648889147398, 1, 3441857232342401030, 1, 17, 2676557274044121094, 3742815563855216646, 1, 3617444239608963078] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_0_8_8_b11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.r suffix205 = some suffix227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.r ([0, 4139773629362126854, 21, 4607655975697195494, 4607717151797807274, 4005276401567649798, 4608354465650708654, 21, 4607250445414461782, 4607443880599308298, 4508110169781634306, 4607365050203015778, 4608023788099735622, 21, 4607874708987630446, 4607865937577625906, 4607366095234417430, 21, 17, 4363995419674690946, 21, 4607514799342797830] ++ tail) = some tail from by
      intro tail
      rfl) suffix227
  | decide +kernel

theorem ok_root_0_8_8_b11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.l suffix227 = some suffix260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.l T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.l ([0, 2100826692009230342, 2387, 1902554470397100038, 2387, 2236198125090234374, 2619, 2101055278264107014, 2387, 2001404401341767686, 2399, 1739976266189930614, 2387, 2181926102470574086, 2399, 1992678513268236294, 2407, 2631732766095286278, 3797105766949371910, 2622471021350395910, 3814900726444073654, 1, 3644690687173476358, 2667955012279345158, 4139528896941056006, 2667295396188905478, 3832571373396378102, 2639847849471942662, 3688456459636032762, 2703798670643896326, 4013224951638933510, 2694563185245380614, 4282931386633462214] ++ tail) = some tail from by
      intro tail
      rfl) suffix260
  | decide +kernel

theorem ok_root_0_8_8_b11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.r suffix260 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.l T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.r ([0, 2387, 4607629516689181506, 2387, 4382546498124606782, 2395, 4608095176725383658, 2387, 4148930522382584682, 2399, 4607294998724095150, 2387, 4301261527628803606, 2399, 4553787857829620546, 2407, 4103683222308064318, 4607252080436602354, 4607427507423783522, 4553147603731417290, 4607374949447355502, 4607805654074549402, 21, 4607691609207859010, 4463743086784228114, 4282930883601598426, 4544139386133924730, 4192859118246775306, 4499103587059395886, 4607409554897659506, 4607541246379420298, 4607295514355321058, 4409497374958054378] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_0_8_8_b11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.l suffix293 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_0_8_8_b11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.r suffix293 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.l T3_0.l.l T4_8.r.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_0_8_8_b11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.l suffix293 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_0_8_8_b11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.r suffix293 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.l T3_0.l.l T4_8.r.r T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_0_8_8_b11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.l suffix293 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_0_8_8_b11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.r suffix293 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.l T3_0.l.r T4_8.r.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_0_8_8_b11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.l suffix293 = some suffix294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.l ([3518836767813730310] ++ tail) = some tail from by
      intro tail
      rfl) suffix294
  | decide +kernel

theorem ok_root_0_8_8_b11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.r suffix294 = some suffix295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.l T3_0.l.r T4_8.r.r T5_8.r.r ([4608122953158902914] ++ tail) = some tail from by
      intro tail
      rfl) suffix295
  | decide +kernel

theorem ok_root_0_8_8_b11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.l suffix295 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_0_8_8_b11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.r suffix296 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.r T3_0.l.l T4_8.r.l T5_8.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_0_8_8_b11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.l suffix297 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_0_8_8_b11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.r suffix298 = some suffix299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.r T3_0.l.l T4_8.r.r T5_8.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix299
  | decide +kernel

theorem ok_root_0_8_8_b11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.l suffix299 = some suffix300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.l ([3634975325754499078] ++ tail) = some tail from by
      intro tail
      rfl) suffix300
  | decide +kernel

theorem ok_root_0_8_8_b11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.r suffix300 = some suffix301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.r T3_0.l.r T4_8.r.l T5_8.r.r ([4454067326490747914] ++ tail) = some tail from by
      intro tail
      rfl) suffix301
  | decide +kernel

theorem ok_root_0_8_8_b11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.l suffix301 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_10.l.r T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.l ([3895621879304126678] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_0_8_8_b11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.r suffix302 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_5.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_10.l.r T2_5.r.r T3_0.l.r T4_8.r.r T5_8.r.r ([4427046105530156874] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_0_8_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.l T4_8.r T5_8.r suffix39 = some suffix303 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_10.l T2_5.r T3_0.l T4_8.r T5_8.r suffix40 = some suffix303
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix111)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix44)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix41)
            · exact ok_root_0_8_8_b11_b0
            · exact ok_root_0_8_8_b11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix43)
            · exact ok_root_0_8_8_b11_b2
            · exact ok_root_0_8_8_b11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix63)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix51)
            · exact ok_root_0_8_8_b11_b4
            · exact ok_root_0_8_8_b11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix86)
            · exact ok_root_0_8_8_b11_b6
            · exact ok_root_0_8_8_b11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix181)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix134)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix112)
            · exact ok_root_0_8_8_b11_b8
            · exact ok_root_0_8_8_b11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix156)
            · exact ok_root_0_8_8_b11_b10
            · exact ok_root_0_8_8_b11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix227)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix205)
            · exact ok_root_0_8_8_b11_b12
            · exact ok_root_0_8_8_b11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix260)
            · exact ok_root_0_8_8_b11_b14
            · exact ok_root_0_8_8_b11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix295)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
            · exact ok_root_0_8_8_b11_b16
            · exact ok_root_0_8_8_b11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
            · exact ok_root_0_8_8_b11_b18
            · exact ok_root_0_8_8_b11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix293)
            · exact ok_root_0_8_8_b11_b20
            · exact ok_root_0_8_8_b11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix294)
            · exact ok_root_0_8_8_b11_b22
            · exact ok_root_0_8_8_b11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix299)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix297)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix296)
            · exact ok_root_0_8_8_b11_b24
            · exact ok_root_0_8_8_b11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix298)
            · exact ok_root_0_8_8_b11_b26
            · exact ok_root_0_8_8_b11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix301)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix300)
            · exact ok_root_0_8_8_b11_b28
            · exact ok_root_0_8_8_b11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix302)
            · exact ok_root_0_8_8_b11_b30
            · exact ok_root_0_8_8_b11_b31

theorem ok_root_0_8_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.r T4_8.l T5_8.l suffix303 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_0_8_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.r T4_8.l T5_8.r suffix303 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.r T4_8.l T5_8.r ([3245091535034916870] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_0_8_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.r T4_8.r T5_8.l suffix304 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_0.r T4_8.r T5_8.l ([0, 2317087124763869190] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_0_8_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.r T4_8.r T5_8.r suffix306 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_0.r T4_8.r T5_8.r ([0, 1, 4510374784981131270, 3439178562423664646, 0, 1, 4456226894016824150, 9, 4609155063614820590, 21, 4437895492561470602, 4041402511434189146, 4240088428692558830, 9, 21, 4608487393356997794, 21, 3181513786237378566, 4608477051986899758, 0, 1, 3136803270797897734, 1, 3532755470638788614, 1, 1, 2326304803571810310, 3334609484213972998, 2209185039595315206, 2407, 3352992940346413062, 1, 3442968372810084630, 1, 1, 3915082517059616774, 1, 1, 3842830790986813446, 2749054465690320902, 4364716690252427270, 1, 4113257710730670086, 0, 4608767666054288102, 4437419773393889458, 4235461551236051906, 4014187210645088802, 4483106225705185862, 21, 4212811460763039042, 3933386042445367602, 4608345109849503010, 4356134880207305186, 2407, 3986980731718789874, 4302680542354076794, 4248408871266564322, 4167502527907755714, 3924211571394419194, 4608280135977677702, 4608174865733428722, 4275031320539171298, 4608565853560329418, 21, 4607928025876755770, 21, 4607822764256016242, 4238817642358131378, 4608363019946865706, 21, 4581266921151264322, 4131052050998798778, 3501471797159555078, 3906470040747652762, 1, 4608628298173096838, 3878477764926640134, 4607717537515533818, 4284210060788741434] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_8_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.l T4_8.l T5_8.l suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.l T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_8_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.l T4_8.l T5_8.r suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.l T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_8_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.l T4_8.r T5_8.l suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_8_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.l T4_8.r T5_8.r suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.l T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_8_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.r T4_8.l T5_8.l suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_8_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.r T4_8.l T5_8.r suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_8_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.r T4_8.r T5_8.l suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_0.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_8_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.r T4_8.r T5_8.r suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_0.r T4_8.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_8_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.l T4_8.l T5_8.l suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.l T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_8_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.l T4_8.l T5_8.r suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.l T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_8_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.l T4_8.r T5_8.l suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.l T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_8_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.l T4_8.r T5_8.r suffix386 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.l T4_8.r T5_8.r ([3940657549151552334] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_0_8_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.r T4_8.l T5_8.l suffix387 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_0_8_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.r T4_8.l T5_8.r suffix387 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_0_8_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.r T4_8.r T5_8.l suffix387 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_0.r T4_8.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_0_8_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.r T4_8.r T5_8.r suffix387 = some suffix388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_0.r T4_8.r T5_8.r ([4238528759469666310] ++ tail) = some tail from by
      intro tail
      rfl) suffix388
  | decide +kernel

theorem ok_root_0_8_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_0.v).add T4_8.v).add T5_8.v) T1_10 T2_5 T3_0 T4_8 T5_8 suffix5 = some suffix388 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_10 T2_5 T3_0 T4_8 T5_8 suffix6 = some suffix388
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix20)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix17)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6)
            · exact ok_root_0_8_8_b0
            · exact ok_root_0_8_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix8)
            · exact ok_root_0_8_8_b2
            · exact ok_root_0_8_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix17)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix17)
            · exact ok_root_0_8_8_b4
            · exact ok_root_0_8_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix17)
            · exact ok_root_0_8_8_b6
            · exact ok_root_0_8_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix303)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix30)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix21)
            · exact ok_root_0_8_8_b8
            · exact ok_root_0_8_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix39)
            · exact ok_root_0_8_8_b10
            · exact ok_root_0_8_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix304)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix303)
            · exact ok_root_0_8_8_b12
            · exact ok_root_0_8_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix306)
            · exact ok_root_0_8_8_b14
            · exact ok_root_0_8_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_8_8_b16
            · exact ok_root_0_8_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_8_8_b18
            · exact ok_root_0_8_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_8_8_b20
            · exact ok_root_0_8_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_8_8_b22
            · exact ok_root_0_8_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_8_8_b24
            · exact ok_root_0_8_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix386)
            · exact ok_root_0_8_8_b26
            · exact ok_root_0_8_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
            · exact ok_root_0_8_8_b28
            · exact ok_root_0_8_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
            · exact ok_root_0_8_8_b30
            · exact ok_root_0_8_8_b31


end MUB6Joint.Seed0Native.Slab10_05
