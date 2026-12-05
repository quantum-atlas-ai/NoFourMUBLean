import MUB6Joint.FirstArithmetic.Parts.Slab00_01.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_0.v).add T2_1.v).add v.v) T1_0 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1, 3173104084601307134, 2624935981823991806, 3038826737674117118] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix4 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1, 1, 2696178439493791310, 2625594887189420810] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix8 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2407191599443979582, 2128636924388539758, 2146872774808984346, 2786978741462450182, 0, 0, 17, 17, 0, 0, 17, 1337565762065647898, 738587428958111986, 1152918117792295282, 17, 1355580040424999282, 720572978883815786, 1229479165529246162, 17, 5, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_1.v).add T3_3.v).add v.v) T1_0 T2_1 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix30 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix30 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix30 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix30 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix30 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([601521410665348942, 1587562854804397814] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix32 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix34 = some suffix37 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([1976049006185179346, 2985145258779095822, 4015312425115119622] ++ tail) = some tail from by
      intro tail
      rfl) suffix37
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix37 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([1, 3462412736887214086, 3565102844605519018] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix40 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([1706862302091313230, 0, 1134904461566297802, 1481681374618191802, 1202458533286331906, 1571753315760219906, 1670832868390179930, 2004099300575667650, 2193250777092309678, 0, 2103177577214744594, 2373077466655135162, 2661018147262412010] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

noncomputable def run_root_3_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_1.v).add T3_3.v).add T4_9.v).add v.v) T1_0 T2_1 T3_3 T4_9 v

theorem ok_root_3_9_0 : run_root_3_9 T5_0 suffix53 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_3_9_1 : run_root_3_9 T5_1 suffix53 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_3_9_2 : run_root_3_9 T5_2 suffix53 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_3_9_3 : run_root_3_9 T5_3 suffix53 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_3_9_4 : run_root_3_9 T5_4 suffix53 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_3_9_5 : run_root_3_9 T5_5 suffix53 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_3_9_6 : run_root_3_9 T5_6 suffix53 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_3_9_7 : run_root_3_9 T5_7 suffix53 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_3_9_8 : run_root_3_9 T5_8 suffix53 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_9 T5_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_3_9_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_0.l T2_1.l T3_3.l T4_9.l T5_9.l suffix55 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_0.l T2_1.l T3_3.l T4_9.l T5_9.l ([657522850011752354] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_3_9_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_0.l T2_1.l T3_3.l T4_9.l T5_9.r suffix56 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_0.l T2_1.l T3_3.l T4_9.l T5_9.r ([1161737191276874402] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_3_9_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_0.l T2_1.l T3_3.l T4_9.r T5_9.l suffix57 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_0.l T2_1.l T3_3.l T4_9.r T5_9.l ([198155740012284002] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

theorem ok_root_3_9_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_0.l T2_1.l T3_3.l T4_9.r T5_9.r suffix58 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_0.l T2_1.l T3_3.l T4_9.r T5_9.r ([0, 450356940819007866, 21, 360284887957752266, 17, 972774402794203562, 459364500699998410, 675537059249064282, 279220369752222250] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_3_9_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_0.l T2_1.l T3_3.r T4_9.l T5_9.l suffix67 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_0.l T2_1.l T3_3.r T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_3_9_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_0.l T2_1.l T3_3.r T4_9.l T5_9.r suffix67 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_0.l T2_1.l T3_3.r T4_9.l T5_9.r ([0, 21, 459364319900919986, 567451046074066842, 783623681827760154] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_3_9_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_0.l T2_1.l T3_3.r T4_9.r T5_9.l suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_0.l T2_1.l T3_3.r T4_9.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_3_9_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_0.l T2_1.l T3_3.r T4_9.r T5_9.r suffix72 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_0.l T2_1.l T3_3.r T4_9.r T5_9.r ([0, 21, 21, 297234973984450802, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_3_9_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_0.l T2_1.r T3_3.l T4_9.l T5_9.l suffix78 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_0.l T2_1.r T3_3.l T4_9.l T5_9.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_3_9_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_0.l T2_1.r T3_3.l T4_9.l T5_9.r suffix79 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_0.l T2_1.r T3_3.l T4_9.l T5_9.r ([1526717714639718362] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_3_9_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_0.l T2_1.r T3_3.l T4_9.r T5_9.l suffix80 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_0.l T2_1.r T3_3.l T4_9.r T5_9.l ([873695993178752970] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_3_9_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_0.l T2_1.r T3_3.l T4_9.r T5_9.r suffix81 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_0.l T2_1.r T3_3.l T4_9.r T5_9.r ([1283524730313587934] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_3_9_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_0.l T2_1.r T3_3.r T4_9.l T5_9.l suffix82 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_0.l T2_1.r T3_3.r T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_3_9_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_0.l T2_1.r T3_3.r T4_9.l T5_9.r suffix82 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_0.l T2_1.r T3_3.r T4_9.l T5_9.r ([1265509374121182834] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_3_9_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_0.l T2_1.r T3_3.r T4_9.r T5_9.l suffix83 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_0.l T2_1.r T3_3.r T4_9.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_3_9_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_0.l T2_1.r T3_3.r T4_9.r T5_9.r suffix83 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_0.l T2_1.r T3_3.r T4_9.r T5_9.r ([0, 693551955714721898, 198156134620653938, 279221150744815506, 8635858087626946] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_3_9_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_0.r T2_1.l T3_3.l T4_9.l T5_9.l suffix88 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_0.r T2_1.l T3_3.l T4_9.l T5_9.l ([666530057889974146] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_3_9_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_0.r T2_1.l T3_3.l T4_9.l T5_9.r suffix89 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_0.r T2_1.l T3_3.l T4_9.l T5_9.r ([0, 17, 1238486544292727010, 17, 1026817293388663138, 882702616263108570, 1143911153918625858, 585465023953487978, 837666319433935082, 17, 9, 17, 17, 17, 1364587733035263930, 17, 1098875312385116258, 17, 13, 17, 1107881906435271010, 963767340936980338, 1238486617357641706, 648515324364818474, 936745352473266354, 17, 17, 17, 17, 17, 1481681246154917690, 17, 1220472382215981066] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_3_9_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_0.r T2_1.l T3_3.l T4_9.r T5_9.l suffix122 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_0.r T2_1.l T3_3.l T4_9.r T5_9.l ([270213265339099242] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_3_9_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_0.r T2_1.l T3_3.l T4_9.r T5_9.r suffix123 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_0.r T2_1.l T3_3.l T4_9.r T5_9.r ([0, 531421631133075818, 801637269380655594, 270213067502479618, 495392722319346074, 21, 99075972676250210, 17, 1062846266651888018, 567450805974911114, 801637728732416282, 261206091761764666, 450356992559565306, 594471897184627050, 909723463028353538, 342270549997037786, 612486128131860858, 27018602152683914, 261205331837913698, 17, 1184443297844750738, 1008802904164461138, 657522721347053642, 0, 17, 17, 17, 855680533645126218, 17, 918731198676068594, 468371468202625306, 666529576887028162, 17, 17, 17, 17, 17, 17, 17, 837666457107278186, 17, 17, 17, 963766761627355762, 17, 1017810278909667554, 531421768613890314, 765608627097749970, 17, 17, 17, 17, 17, 17, 17, 945752719457626482, 369292388471875858, 621493598245718506] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

theorem ok_root_3_9_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_0.r T2_1.l T3_3.r T4_9.l T5_9.l suffix181 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_0.r T2_1.l T3_3.r T4_9.l T5_9.l ([459364707194242482] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_3_9_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_0.r T2_1.l T3_3.r T4_9.l T5_9.r suffix182 = some suffix234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_0.r T2_1.l T3_3.r T4_9.l T5_9.r ([0, 774616431364769546, 1017810596213540722, 369292456604985282, 585464989367552066, 216170146332587842, 1053839754131179106, 1283523171595503306, 684544584980252450, 909724377085142930, 639508742998627930, 882702779581064778, 1161925689930159802, 468371579821868850, 720572840925857706, 396314037164676594, 1, 1445652706775459298, 801638141066339954, 0, 17, 1229479855933769498, 837666826114303818, 1017810647874570146, 990789402201376290, 1152918868368307802, 729580641190807186, 891710090182059730, 17, 17, 17, 1143911514662258514, 1, 1265508927688152594, 864688681459238474, 1035825346885101186, 17, 1319551797000292034, 909724377278039802, 1116889771032725338, 1, 1256501634078373338, 810645417370707482, 999796438360581722, 17, 17, 17, 1247494246025127674, 1, 1, 1152918911494039026, 864688707397031106] ++ tail) = some tail from by
      intro tail
      rfl) suffix234
  | decide +kernel

theorem ok_root_3_9_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_0.r T2_1.l T3_3.r T4_9.r T5_9.l suffix234 = some suffix235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_0.r T2_1.l T3_3.r T4_9.r T5_9.l ([8855202671527754] ++ tail) = some tail from by
      intro tail
      rfl) suffix235
  | decide +kernel

theorem ok_root_3_9_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_0.r T2_1.l T3_3.r T4_9.r T5_9.r suffix235 = some suffix419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_0.r T2_1.l T3_3.r T4_9.r T5_9.r ([0, 21, 63047432986691882, 21, 8512120264968290, 288227852449966058, 0, 468371751234627650, 621494001008847002, 21, 324256434452228402, 21, 450357421293783050, 21, 17, 765609240532019290, 351278238366460034, 495393280312764650, 468371974463965050, 612487059322234818, 21, 288227920775391322, 522414912478799890, 684544327148030066, 225177363085273250, 369292353517127970, 360285523445311346, 495393383283238850, 21, 108083849999321210, 17, 828659583842666538, 396314200372652122, 549436415812266194, 522415152888022826, 666530229152163698, 198156031508465594, 315249492870432802, 21, 8890240712550802, 8908133127505802, 21, 36026024511227930, 0, 297234742400157810, 477378461123143938, 21, 81061651325381114, 21, 225177165433268282, 21, 432342808438392866, 612486561512720546, 99076453469497554, 252198565880236418, 252199063845111658, 387306854988736466, 21, 8907764020152506, 369292250639370314, 576457507013806314, 8986688599034146, 153119060855794194, 153119743403657066, 306241847182600178, 21, 8740432438167826, 504400333849085938, 702558442499991674, 153119563232749754, 324256014056958346, 315249415779264266, 477378761754216314, 8872751631214562, 8934040814561426, 21, 8634767895800258, 6555360563262338, 7975619449571546, 405321391381309274, 0, 576458056543102938, 756601843968780362, 270213307928365186, 432342653936789786, 414328701877757722, 558443726619076466, 27019185756932034, 126098188513429578, 17, 918731516344379378, 450357353052022826, 621493932658141370, 576458339902015178, 738587788914222866, 225177620800145258, 351278264245356506, 648515599133665178, 855680941382264850, 333263634117830746, 513407327129659666, 477379070983390898, 648515659145971466, 63047948558706546, 171134107662198794, 17, 1026817830192474026, 513407696421349370, 720573021540346010, 657523124696991306, 846674154301941394, 279220816462743298, 55, 8969508880509018, 0, 21, 18011488621062690, 8617399131384530, 21, 8644061936519474, 21, 117091023903189234, 252198772206021050, 21, 8810956060306106, 8820207001061426, 8846432079702234, 21, 8415544241678778, 8942931614492986, 63047321937480282, 8582069048912722, 21, 8591216927189306, 8125153315375674, 153119760968624354, 315249029801691626, 8749589685012938, 8784430727793482, 8811411109242866, 8811213658040522, 21, 8266002481089026, 63048146244724226, 0, 198156194642052650, 297235283214095962, 21, 8741119230486346, 8917401432519906, 21, 387307421840598482, 513408142519813610, 8943583904892530, 8969911953827498, 180142225352848450, 8530554147218810, 252199407459419522, 369292885959423370, 8741239699179114, 8688368651839146, 8899955418092390, 8152382704575802, 1, 594472978871227642, 8943644202173882, 8943601210623434, 1, 8346094177010706, 0, 21, 21, 8433445321967570, 21, 21, 21, 8107938751473674, 9, 21, 8451149353248506, 8257626892887906, 7743150468368586, 7673262450804210, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix419
  | decide +kernel

theorem ok_root_3_9_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_0.r T2_1.r T3_3.l T4_9.l T5_9.l suffix419 = some suffix420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.l.v) T1_0.r T2_1.r T3_3.l T4_9.l T5_9.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix420
  | decide +kernel

theorem ok_root_3_9_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_0.r T2_1.r T3_3.l T4_9.l T5_9.r suffix420 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_9.r.v) T1_0.r T2_1.r T3_3.l T4_9.l T5_9.r ([0, 17, 9, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_3_9_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_0.r T2_1.r T3_3.l T4_9.r T5_9.l suffix429 = some suffix430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.l.v) T1_0.r T2_1.r T3_3.l T4_9.r T5_9.l ([972775150654687130] ++ tail) = some tail from by
      intro tail
      rfl) suffix430
  | decide +kernel

theorem ok_root_3_9_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_0.r T2_1.r T3_3.l T4_9.r T5_9.r suffix430 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_9.r.v) T1_0.r T2_1.r T3_3.l T4_9.r T5_9.r ([0, 17, 17, 17, 1134904324328122538, 17, 855681216586353050, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 5, 5, 1071853861529332082, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_3_9_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_0.r T2_1.r T3_3.r T4_9.l T5_9.l suffix468 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.l.v) T1_0.r T2_1.r T3_3.r T4_9.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_3_9_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_0.r T2_1.r T3_3.r T4_9.l T5_9.r suffix468 = some suffix479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_9.r.v) T1_0.r T2_1.r T3_3.r T4_9.l T5_9.r ([0, 9, 17, 1247494563680642786, 1080861738169967970, 17, 1742890513917125906, 17, 1445652913097106922, 1364588575033557870, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix479
  | decide +kernel

theorem ok_root_3_9_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_0.r T2_1.r T3_3.r T4_9.r T5_9.l suffix479 = some suffix480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.l.v) T1_0.r T2_1.r T3_3.r T4_9.r T5_9.l ([675537764411712986] ++ tail) = some tail from by
      intro tail
      rfl) suffix480
  | decide +kernel

theorem ok_root_3_9_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_0.r T2_1.r T3_3.r T4_9.r T5_9.r suffix480 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_9.r.v) T1_0.r T2_1.r T3_3.r T4_9.r T5_9.r ([0, 666530392804976458, 0, 17, 17, 17, 675537316838099114, 17, 774616688756557698, 351278470194120634, 477379156555466762, 9, 17, 17, 675537591581894594, 17, 17, 17, 738587668772202626, 17, 837667075016902434, 387307267305318250, 522415144331462594, 17, 17, 17, 17, 17, 17, 17, 738588003637159778, 270213720462788666, 378300025477638410, 450357936823871098, 8671094267578386, 1301538094413039394, 927739514872776810, 1035826214551774554, 13, 801638364613895826, 0, 17, 17, 17, 828659601307412570, 17, 927739059045656234, 432343272277952258, 585465539240404834, 17, 17, 17, 17, 17, 1134904727690757690, 17, 837667221326456546, 17, 17, 17, 55, 17, 1053839840114329098, 495393684383532674, 55, 17, 17, 17, 17, 17, 1292530740498163058, 17, 2161727196186890654, 423336082224744362, 0, 17, 495393246464149850, 5, 5, 36026591329126346, 117091255764289642, 21, 8600356642318730, 5, 5, 279221065604032346, 414328968492099554, 5, 387307036005558394, 594472344053549434, 5, 36026625915185002, 108084074049824818, 8565335655106706, 8424495456184778, 5, 5, 315249957372094154, 477379483944970082, 5, 0, 585465865473746274, 729581010415469930, 171134811743397362, 243192379885749770, 450358288764367790, 8759432761558130, 963768285397959906, 13, 531422893333734746, 13, 13, 1, 846674678128804946, 189149322089751818, 261206941822035146, 1, 8566344244003398, 1125898009506145150, 459365445660132402, 612487970303869854, 269854751165775878, 0, 8697456827442914, 8635884193015610, 8152176905848938, 8152554519651850, 21, 8891194094642778, 8293146330605546, 13, 13, 8618429689103930, 8433806417692274, 7787388757084218, 7726395507934370, 7119482901997234, 8662985897501898, 7770299379472218, 7718303923601982, 6882675970630962, 2913828599243186738, 1283523988958222234, 1463668505908961894, 612489057993814998] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_3_9_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_1.v).add T3_3.v).add T4_9.v).add T5_9.v) T1_0 T2_1 T3_3 T4_9 T5_9 suffix54 = some suffix625 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_1 T3_3 T4_9 T5_9 suffix55 = some suffix625
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix88)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix78)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix67)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix57)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix56)
            · exact ok_root_3_9_9_b0
            · exact ok_root_3_9_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix58)
            · exact ok_root_3_9_9_b2
            · exact ok_root_3_9_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix72)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix67)
            · exact ok_root_3_9_9_b4
            · exact ok_root_3_9_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix72)
            · exact ok_root_3_9_9_b6
            · exact ok_root_3_9_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix82)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix80)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
            · exact ok_root_3_9_9_b8
            · exact ok_root_3_9_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix81)
            · exact ok_root_3_9_9_b10
            · exact ok_root_3_9_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix83)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix82)
            · exact ok_root_3_9_9_b12
            · exact ok_root_3_9_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix83)
            · exact ok_root_3_9_9_b14
            · exact ok_root_3_9_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix419)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix181)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix122)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix89)
            · exact ok_root_3_9_9_b16
            · exact ok_root_3_9_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix123)
            · exact ok_root_3_9_9_b18
            · exact ok_root_3_9_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix234)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
            · exact ok_root_3_9_9_b20
            · exact ok_root_3_9_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix235)
            · exact ok_root_3_9_9_b22
            · exact ok_root_3_9_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix429)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix420)
            · exact ok_root_3_9_9_b24
            · exact ok_root_3_9_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix430)
            · exact ok_root_3_9_9_b26
            · exact ok_root_3_9_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix479)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
            · exact ok_root_3_9_9_b28
            · exact ok_root_3_9_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix480)
            · exact ok_root_3_9_9_b30
            · exact ok_root_3_9_9_b31

theorem ok_root_3_9_10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_10.l.v) T1_0.l T2_1.l T3_3.l T4_9.l T5_10.l suffix626 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_10.l.v) T1_0.l T2_1.l T3_3.l T4_9.l T5_10.l ([1490687968106568146] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_3_9_10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_10.r.v) T1_0.l T2_1.l T3_3.l T4_9.l T5_10.r suffix627 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_10.r.v) T1_0.l T2_1.l T3_3.l T4_9.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_3_9_10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_10.l.v) T1_0.l T2_1.l T3_3.l T4_9.r T5_10.l suffix627 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_10.l.v) T1_0.l T2_1.l T3_3.l T4_9.r T5_10.l ([0, 666529288688503434, 981781532956494362] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_3_9_10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_10.r.v) T1_0.l T2_1.l T3_3.l T4_9.r T5_10.r suffix630 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_10.r.v) T1_0.l T2_1.l T3_3.l T4_9.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_3_9_10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_10.l.v) T1_0.l T2_1.l T3_3.r T4_9.l T5_10.l suffix630 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_10.l.v) T1_0.l T2_1.l T3_3.r T4_9.l T5_10.l ([1143586023829633442] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_3_9_10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_10.r.v) T1_0.l T2_1.l T3_3.r T4_9.l T5_10.r suffix631 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_10.r.v) T1_0.l T2_1.l T3_3.r T4_9.l T5_10.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_3_9_10_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_10.l.v) T1_0.l T2_1.l T3_3.r T4_9.r T5_10.l suffix632 = some suffix643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_10.l.v) T1_0.l T2_1.l T3_3.r T4_9.r T5_10.l ([0, 126097638237977218, 21, 8432877573380578, 540429104330926554, 954759882831166258, 8846148075227906, 8864100363975010, 422983961459350250, 8160602768386602, 7975755446111254] ++ tail) = some tail from by
      intro tail
      rfl) suffix643
  | decide +kernel

theorem ok_root_3_9_10_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_10.r.v) T1_0.l T2_1.l T3_3.r T4_9.r T5_10.r suffix643 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.l.v).add T3_3.r.v).add T4_9.r.v).add T5_10.r.v) T1_0.l T2_1.l T3_3.r T4_9.r T5_10.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_3_9_10_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_10.l.v) T1_0.l T2_1.r T3_3.l T4_9.l T5_10.l suffix644 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_10.l.v) T1_0.l T2_1.r T3_3.l T4_9.l T5_10.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_3_9_10_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_10.r.v) T1_0.l T2_1.r T3_3.l T4_9.l T5_10.r suffix645 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.l.v).add T5_10.r.v) T1_0.l T2_1.r T3_3.l T4_9.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_3_9_10_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_10.l.v) T1_0.l T2_1.r T3_3.l T4_9.r T5_10.l suffix645 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_10.l.v) T1_0.l T2_1.r T3_3.l T4_9.r T5_10.l ([1598775299709651770] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_3_9_10_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_10.r.v) T1_0.l T2_1.r T3_3.l T4_9.r T5_10.r suffix646 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.l.v).add T4_9.r.v).add T5_10.r.v) T1_0.l T2_1.r T3_3.l T4_9.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_3_9_10_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_10.l.v) T1_0.l T2_1.r T3_3.r T4_9.l T5_10.l suffix646 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_10.l.v) T1_0.l T2_1.r T3_3.r T4_9.l T5_10.l ([2075093133874227338] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_3_9_10_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_10.r.v) T1_0.l T2_1.r T3_3.r T4_9.l T5_10.r suffix647 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.l.v).add T5_10.r.v) T1_0.l T2_1.r T3_3.r T4_9.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_3_9_10_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_10.l.v) T1_0.l T2_1.r T3_3.r T4_9.r T5_10.l suffix647 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_10.l.v) T1_0.l T2_1.r T3_3.r T4_9.r T5_10.l ([0, 981782168158718274, 9, 387307163948788394, 783623621202644126, 459365126545336458, 1273848069769689490, 8565549045279226, 8495265223445630, 9, 990789908880271914, 9, 279221880502544770, 1080220567423929122] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_3_9_10_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_10.r.v) T1_0.l T2_1.r T3_3.r T4_9.r T5_10.r suffix661 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_1.r.v).add T3_3.r.v).add T4_9.r.v).add T5_10.r.v) T1_0.l T2_1.r T3_3.r T4_9.r T5_10.r ([0, 1363071402548825398] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_3_9_10_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_10.l.v) T1_0.r T2_1.l T3_3.l T4_9.l T5_10.l suffix663 = some suffix675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_10.l.v) T1_0.r T2_1.l T3_3.l T4_9.l T5_10.l ([0, 1454659231552604362, 1166428718301546898, 9, 1418630572089764098, 9, 13, 1328558013030394218, 1715867683987573130, 1823954504000620490, 1607781533293889722, 2211263230090521034] ++ tail) = some tail from by
      intro tail
      rfl) suffix675
  | decide +kernel

theorem ok_root_3_9_10_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_10.r.v) T1_0.r T2_1.l T3_3.l T4_9.l T5_10.r suffix675 = some suffix675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.l.v).add T5_10.r.v) T1_0.r T2_1.l T3_3.l T4_9.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix675
  | decide +kernel

theorem ok_root_3_9_10_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_10.l.v) T1_0.r T2_1.l T3_3.l T4_9.r T5_10.l suffix675 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_10.l.v) T1_0.r T2_1.l T3_3.l T4_9.r T5_10.l ([0, 819651418547456634, 387305768906779546, 1134903710064241138, 1661824256166177594, 765608506771385122, 13, 1017809441634454146, 13, 621492494607264738, 1598773948066097762, 2908516124395339406, 2156929558008671034, 1053838470983412594, 2102464150836513966] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_3_9_10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_10.r.v) T1_0.r T2_1.l T3_3.l T4_9.r T5_10.r suffix690 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.l.v).add T4_9.r.v).add T5_10.r.v) T1_0.r T2_1.l T3_3.l T4_9.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_3_9_10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_10.l.v) T1_0.r T2_1.l T3_3.r T4_9.l T5_10.l suffix690 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_10.l.v) T1_0.r T2_1.l T3_3.r T4_9.l T5_10.l ([0, 5, 900716589248280834, 1418629944438192698, 5, 5, 9, 1229479675310360642, 1778865644582009162, 927738946676791010, 1796185894772316178, 1562745674124220226, 0, 13, 5, 1364587569784768434, 5, 1152918301625387106, 13, 999796180490696578, 5, 13, 5, 1481681057075914602, 13, 1283522549164886066, 13, 5, 1143911256964527898, 1562745588216461226, 1940756775271143866, 702558248602883650, 5, 1832961990825498210, 2427225721378559778, 0, 1445652466081138538, 1724875428011710410, 1256501204623370250, 1580760081223264410, 1364587904616199826, 5, 1125897081625515810, 1445652388595758994, 1535724553025537826, 9, 1382602097168279474, 1706861012406085682, 1472674381488535114, 1742890195653670538, 1265508773052532418, 1589767713993086762, 1562745979133691674, 1887004881495005058, 1391609081850816458, 1796932665827256426, 1499695841948063250, 1841969172816582234, 1265508584241780394, 1688846588110346018, 1661825273922766530, 1977077015675651874, 1526717190821939042, 1932040826321192946, 1607782335991879098, 1941048501956990450, 1427638299558667826, 1850976363539986066, 2346371355730483370, 1914027213321745382, 0, 954760630692484586, 5, 1391609854383371570, 5, 1125897510921139594, 1454660111526434226, 918732366023283654, 5, 5, 1107882983705359626, 1553739054296208658, 5, 1, 1914027264769004626, 1292530697159087234, 1760904843162621034, 1, 1742512959902445998, 2714422964622644754] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_3_9_10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_10.r.v) T1_0.r T2_1.l T3_3.r T4_9.l T5_10.r suffix780 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_1.l.v).add T3_3.r.v).add T4_9.l.v).add T5_10.r.v) T1_0.r T2_1.l T3_3.r T4_9.l T5_10.r ([3549994163447528294] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_3_9_10_b22_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_0.r.l T2_1.l.l T3_3.r.l T4_9.r.l T5_10.l.l suffix782 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_0.r.l T2_1.l.l T3_3.r.l T4_9.r.l T5_10.l.l ([0, 558443228327340466, 5, 684544120872241490, 954759827751217642, 351277722978839066, 1, 468371587808004290, 711565718364080466, 21, 261205704443775578, 639507858503502266, 13, 234183819386235594, 5, 5, 21, 27018004431539114, 765608785399744850, 1071853203398347274, 405320755424299586, 711565070381402970, 522414688922675354, 801637530581612882, 45033103028906402, 279219841094462154] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_3_9_10_b22_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_0.r.l T2_1.l.l T3_3.r.l T4_9.r.l T5_10.l.r suffix808 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_0.r.l T2_1.l.l T3_3.r.l T4_9.r.l T5_10.l.r ([729543562323565718] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_3_9_10_b22_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_0.r.l T2_1.l.l T3_3.r.l T4_9.r.r T5_10.l.l suffix809 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.l.v) T1_0.r.l T2_1.l.l T3_3.r.l T4_9.r.r T5_10.l.l ([8520177841433434] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_3_9_10_b22_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_0.r.l T2_1.l.l T3_3.r.l T4_9.r.r T5_10.l.r suffix810 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_1.l.l.v).add T3_3.r.l.v).add T4_9.r.r.v).add T5_10.l.r.v) T1_0.r.l T2_1.l.l T3_3.r.l T4_9.r.r T5_10.l.r ([62474256833847022] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_3_9_10_b22_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_0.r.l T2_1.l.l T3_3.r.r T4_9.r.l T5_10.l.l suffix811 = some suffix822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.l.v) T1_0.r.l T2_1.l.l T3_3.r.r T4_9.r.l T5_10.l.l ([0, 5, 5, 21, 21, 5, 5, 21, 8652599619279274, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix822
  | decide +kernel

theorem ok_root_3_9_10_b22_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_0.r.l T2_1.l.l T3_3.r.r T4_9.r.l T5_10.l.r suffix822 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_1.l.l.v).add T3_3.r.r.v).add T4_9.r.l.v).add T5_10.l.r.v) T1_0.r.l T2_1.l.l T3_3.r.r T4_9.r.l T5_10.l.r ([332044760078351382] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_01
