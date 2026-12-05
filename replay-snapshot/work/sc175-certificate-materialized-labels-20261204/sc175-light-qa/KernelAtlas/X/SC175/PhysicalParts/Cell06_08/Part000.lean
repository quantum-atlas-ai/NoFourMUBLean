import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell06_08
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_8.v).add v.v) T1_6 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([3107490642116958114, 5, 2758457762818297862, 0, 3314656518065541678, 3163007656502808582, 0, 7672360801503042, 0, 240811531636307426, 7082284418970826, 7485886866134834, 7609809204901474, 367430405826991986, 7521406036055626, 6386796296083778, 6923980237051962, 0, 7733280576746890, 0, 1218232503156316306, 0, 906789959468316154, 547091846816330914, 1280641981193647386, 6035712717461346, 1159606543188744170, 583665198141798050, 1785175882642102386, 1362330441918445434, 392908598889413130, 6439744409794754, 744273421512210890, 0, 295453809751094158, 331992229906216314, 1272954348686538418, 7064940623476698, 402959374470871298, 7338110075390042, 2092415613141350922, 0, 0, 0, 1389393733560038862, 7452845244680234, 7716333819951530, 2173454262674135906, 2956621959570357162] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_8.v).add T3_1.v).add v.v) T1_6 T2_8 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix49 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([3098483606289126938, 3108639056116838654, 2812333712664064006] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix52 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([3251817332862603270, 3099965955060424710, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix55 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([3233591631193395398, 3432427399708205062, 3415358606569455622] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix58 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([3432976941041606662] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix59 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([3501251742943363078] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix60 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix60 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix60 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix60 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

noncomputable def run_root_1_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_1.v).add T4_9.v).add v.v) T1_6 T2_8 T3_1 T4_9 v

theorem ok_root_1_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.l T4_9.l T5_0.l suffix62 = some suffix63 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.l T4_9.l T5_0.l ([303994378882380670] ++ tail) = some tail from by
      intro tail
      rfl) suffix63
  | decide +kernel

theorem ok_root_1_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.l T4_9.l T5_0.r suffix63 = some suffix63 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.l T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix63
  | decide +kernel

theorem ok_root_1_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.l T4_9.r T5_0.l suffix63 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.l T4_9.r T5_0.l ([0, 259125099876054602, 537811414635509658, 466141054681216618, 771611867981280890, 736075862423631050, 132276608395376690, 356915926664214338] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_1_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.l T4_9.r T5_0.r suffix71 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.l T4_9.r T5_0.r ([583270684348641710] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.r T4_9.l T5_0.l suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.r T4_9.l T5_0.r suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.r T4_9.r T5_0.l suffix72 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.r T4_9.r T5_0.l ([1604228941424349254] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_1_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.r T4_9.r T5_0.r suffix73 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.r T4_9.r T5_0.r ([1686415665217818630] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_1_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.l T4_9.l T5_0.l suffix74 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.l T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_1_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.l T4_9.l T5_0.r suffix74 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.l T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_1_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.l T4_9.r T5_0.l suffix74 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.l T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_1_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.l T4_9.r T5_0.r suffix74 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.l T4_9.r T5_0.r ([6132882065937802] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_1_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.r T4_9.l T5_0.l suffix75 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_1_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.r T4_9.l T5_0.r suffix75 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_1_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.r T4_9.r T5_0.l suffix75 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.r T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_1_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.r T4_9.r T5_0.r suffix75 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.r T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_1_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.l T4_9.l T5_0.l suffix75 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.l T4_9.l T5_0.l ([0, 160493907438729098, 259511655807841674] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_1_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.l T4_9.l T5_0.r suffix78 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.l T4_9.l T5_0.r ([0, 106776484982552106, 89074708309341362, 287070295938822942] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_1_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.l T4_9.r T5_0.l suffix82 = some suffix179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.l T4_9.r T5_0.l ([0, 367035019417352226, 286313514111334130, 565043757787904082, 493347043897505570, 9, 502284252583294250, 753772979023771482, 727270625390884226, 6536303906576546, 231021024878000690, 132425824115620074, 23996755175536578, 9, 275881580512147506, 421297687724292338, 331542629235816386, 709404909908154650, 538611334770587642, 511035463490861114, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 799072282554095762, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 835, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 6694238444001650, 285283693184908050, 159640532157462986, 6069853873920290, 590680014630574986, 0, 51360738580626162, 68899976545041462, 835, 9, 9, 5528679278943226, 5656239614565550, 9, 9, 579, 105042976685685870, 579, 579, 131154342575848958, 579, 9, 9, 5708852963958022, 293090801661369910] ++ tail) = some tail from by
      intro tail
      rfl) suffix179
  | decide +kernel

theorem ok_root_1_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.l T4_9.r T5_0.r suffix179 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.l T4_9.r T5_0.r ([0, 241629636239291810, 232957001800348730, 448707155030177226, 458092908105430106, 520809163505267486, 593350928875122934, 1398088519610863622, 836457270370890054, 6958790981056346, 21, 69868267954501514, 34305951313950242, 24683155013236114, 61345613932917614, 267639945881974266, 313379981323400134, 277842798940518002, 260158614419797250, 484937901302347434, 485303316784346426, 0, 579, 579, 579, 579, 579, 579, 579, 358899053443937970, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 584664477643829630, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 0, 579, 1, 579, 1017396922861744934, 579, 579, 579, 579, 692812243045184610, 547, 764878598749287530, 579, 1, 579, 1107548355115872662, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 7116794204403730, 7495352324044482, 88075828256045146, 61511970569844450, 0, 60816744461105562, 151284741302122578, 9, 187190573600339778, 6703351995455946, 9, 9, 124342239638845562, 579, 579, 106240035052844898, 579, 579, 9, 651, 651, 0, 250751158472144642, 385947370241652002, 651, 223799869297391394, 651, 651, 579, 651, 651, 651, 651, 651, 0, 123840699425618354, 214317492351268962, 195854261467216330, 547, 579, 579, 579, 579, 6210573528070970, 6659277083064818, 6122509585791858, 15613605332384282, 9, 6193247730653690, 5344210500459622, 6078795517704770, 579, 579, 579, 579, 579, 579, 579, 579, 6254407964310418, 651, 6183927609752522, 33689439020513898, 5476091715820718, 651, 5335242642259214, 579, 0, 313792705597536018, 422235544269878730, 547, 547, 457978507247482202, 665694137516815190, 547, 547, 651, 651, 547, 547, 651, 651, 547, 547, 579, 651, 547, 547, 579, 579, 547, 547, 651, 651, 547, 547, 651, 651, 547, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_1_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.r T4_9.l T5_0.l suffix395 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.r T4_9.l T5_0.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_1_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.r T4_9.l T5_0.r suffix396 = some suffix397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.r T4_9.l T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix397
  | decide +kernel

theorem ok_root_1_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.r T4_9.r T5_0.l suffix397 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.r T4_9.r T5_0.l ([0, 871157841669353582, 1261840341929776490, 1172503089387663678, 2883520752812933126, 1243351650181183234, 9, 1317295379107287510, 2892838285499643238, 0, 579, 579, 579, 579, 579, 2009447457849369534, 579, 579, 671498998354729794, 579, 579, 9, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 3735185387174735878, 3886614235110946162, 4175918249529421830, 9, 9, 0, 914350824525507614, 9, 9, 579, 9, 579, 579, 9, 3517319365768992722] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_1_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.r T4_9.r T5_0.r suffix450 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_6.r T2_8.l T3_1.r T4_9.r T5_0.r ([0, 1425857608559218694, 1596800803026735110, 1, 1, 987403193119437494, 1254316597694590982, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 1957871994152992774, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 3254161925400207366, 3501648918831431686, 1, 0, 141785739229655942, 579, 579, 579, 9, 1362895690177249286, 0, 579, 579, 579, 579, 2567059428126836698, 3180543902059843590, 2675145750271322218, 579, 9, 554608444031711666, 1004308699783195766, 1478564486173524830, 2440958191472904986, 2711174624524048602, 579, 579, 579, 579, 579, 579, 579, 579, 9, 579, 579, 579, 1803258988638720906, 2720181522879249282, 579, 0, 890601964524425222, 1, 579, 1724164088226205702, 1, 3200171754967900166, 1, 6246948193334386, 719373128987103238, 41994167273911522, 791369090202497030, 3423263481750196806, 3272088877822009350, 579, 579, 579, 579, 579, 579, 579, 579, 651, 651, 579, 547, 3689424460139549486, 3537942199390908422, 579, 1578440673057320966, 3968295724940006078, 3600429610473213958] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_1_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.l T4_9.l T5_0.l suffix584 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.l T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_1_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.l T4_9.l T5_0.r suffix584 = some suffix585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.l.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.l T4_9.l T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix585
  | decide +kernel

theorem ok_root_1_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.l T4_9.r T5_0.l suffix585 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.l T4_9.r T5_0.l ([0, 5849908346952530, 437329547356388298] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_1_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.l T4_9.r T5_0.r suffix588 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.l.v).add T4_9.r.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.l T4_9.r T5_0.r ([0, 6325498288036114, 21, 5626437021022370, 6422766429222538, 21, 21, 6439546841217490, 6941224417859698, 6035369321052466, 6774558501156610, 5639334899931626, 0, 651, 651, 6606612177230354, 7081738316511418, 651, 651, 6096602376477250, 6844441608288250, 21, 21, 5538076541123570, 6237520102373874, 651, 651, 651, 651, 651, 651, 651, 547, 651, 6228311684119418, 651, 651, 651, 651, 651, 59124223443344282, 5965283860076914] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_1_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.r T4_9.l T5_0.l suffix630 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_1_9_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.r T4_9.l T5_0.r suffix630 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.l.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_1_9_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.r T4_9.r T5_0.l suffix630 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.l.v) T1_6.r T2_8.r T3_1.r T4_9.r T5_0.l ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_1_9_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.r T4_9.r T5_0.r suffix632 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.r.v).add T3_1.r.v).add T4_9.r.v).add T5_0.r.v) T1_6.r T2_8.r T3_1.r T4_9.r T5_0.r ([0, 986558828318263218, 509951641831027598, 654572828593079238, 0, 9, 968279988671900798, 2431950992251702042, 9, 9, 1206970837557800182, 9, 2702167115813395314, 1405129289705237854, 9, 0, 599468630114003514, 6027217599247690, 2684153078316177626, 3270246647452013214, 815263171637513286, 338383048568568322, 651, 651, 651, 651, 3062455760530479346, 651, 1483178548064174950, 651, 651, 651, 2648123903172221778, 651, 3278628628409407570, 3571961434206245798, 851539049534908698] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_1_9_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_1.v).add T4_9.v).add T5_0.v) T1_6 T2_8 T3_1 T4_9 T5_0 suffix61 = some suffix669 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_8 T3_1 T4_9 T5_0 suffix62 = some suffix669
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix72)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix63)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix63)
            · exact ok_root_1_9_0_b0
            · exact ok_root_1_9_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix71)
            · exact ok_root_1_9_0_b2
            · exact ok_root_1_9_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix72)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix72)
            · exact ok_root_1_9_0_b4
            · exact ok_root_1_9_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix73)
            · exact ok_root_1_9_0_b6
            · exact ok_root_1_9_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
            · exact ok_root_1_9_0_b8
            · exact ok_root_1_9_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
            · exact ok_root_1_9_0_b10
            · exact ok_root_1_9_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
            · exact ok_root_1_9_0_b12
            · exact ok_root_1_9_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix75)
            · exact ok_root_1_9_0_b14
            · exact ok_root_1_9_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix82)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix78)
            · exact ok_root_1_9_0_b16
            · exact ok_root_1_9_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix179)
            · exact ok_root_1_9_0_b18
            · exact ok_root_1_9_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix396)
            · exact ok_root_1_9_0_b20
            · exact ok_root_1_9_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix450)
            · exact ok_root_1_9_0_b22
            · exact ok_root_1_9_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
            · exact ok_root_1_9_0_b24
            · exact ok_root_1_9_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
            · exact ok_root_1_9_0_b26
            · exact ok_root_1_9_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
            · exact ok_root_1_9_0_b28
            · exact ok_root_1_9_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
            · exact ok_root_1_9_0_b30
            · exact ok_root_1_9_0_b31

theorem ok_root_1_9_1 : run_root_1_9 T5_1 suffix669 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_1 ([0, 520722164731498502, 8098817144172622, 0, 1, 43726884424381634, 404059281764118958, 539698746506605502, 891173675808378886, 1062380735643422726, 21, 79944548184225138, 107239409123848606, 0, 629761951248938122, 972440546641441174, 359176443529262578, 593610266785084310, 575762667474515138, 656853814619403474, 792278702980330390, 909513245604180382, 999585186511319502, 1319552209532022982, 651, 386277107287717418, 521737167110665450, 651, 547, 846454174852837862, 0, 1, 0, 1, 1616042710340513798, 1, 2165816133082406918, 1, 1, 651, 651, 2075726702925815814, 3380949135339814918, 1, 0, 7109161875526802, 21, 7399398501364994, 0, 21, 205706799838393794, 651, 651, 21, 651, 651, 651, 127, 651, 651, 7984578643792622, 21, 0, 853734292263612422, 3343671921476481030, 5781992313468098] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_1_9_2 : run_root_1_9 T5_2 suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_1_9_3 : run_root_1_9 T5_3 suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_1_9_4 : run_root_1_9 T5_4 suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_1_9_5 : run_root_1_9 T5_5 suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_1_9_6 : run_root_1_9 T5_6 suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_1_9_7 : run_root_1_9 T5_7 suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_1_9_8 : run_root_1_9 T5_8 suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_1_9_9 : run_root_1_9 T5_9 suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_1_9_10 : run_root_1_9 T5_10 suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_1_9_11 : run_root_1_9 T5_11 suffix735 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_11 ([0, 1198965503700235810, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix61 = some suffix739 := by
  have h12 : allH [] run_root_1_9 suffix739 = some suffix739 := rfl
  have h11 := prepend (f := run_root_1_9) ok_root_1_9_11 h12
  have h10 := prepend (f := run_root_1_9) ok_root_1_9_10 h11
  have h9 := prepend (f := run_root_1_9) ok_root_1_9_9 h10
  have h8 := prepend (f := run_root_1_9) ok_root_1_9_8 h9
  have h7 := prepend (f := run_root_1_9) ok_root_1_9_7 h8
  have h6 := prepend (f := run_root_1_9) ok_root_1_9_6 h7
  have h5 := prepend (f := run_root_1_9) ok_root_1_9_5 h6
  have h4 := prepend (f := run_root_1_9) ok_root_1_9_4 h5
  have h3 := prepend (f := run_root_1_9) ok_root_1_9_3 h4
  have h2 := prepend (f := run_root_1_9) ok_root_1_9_2 h3
  have h1 := prepend (f := run_root_1_9) ok_root_1_9_1 h2
  have h0 := prepend (f := run_root_1_9) ok_root_1_9_0 h1
  exact h0

noncomputable def run_root_1_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_8.v).add T3_1.v).add T4_10.v).add v.v) T1_6 T2_8 T3_1 T4_10 v

theorem ok_root_1_10_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.l T4_10.l T5_0.l suffix740 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.l T4_10.l T5_0.l ([1923043276692854198] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_1_10_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.l T4_10.l T5_0.r suffix741 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.l T4_10.l T5_0.r ([0, 664545891826267450, 673993191740928982, 5, 5, 1006617509945668390, 1079264776808296734, 1272083545778549614, 1353817193816518998, 312675808785200922, 277175038992446914, 591626238079006570, 5, 591433132280903090, 610177898116019126, 906293637124453922, 925139566531179530] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_1_10_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.l T4_10.r T5_0.l suffix758 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.l T4_10.r T5_0.l ([2062926981493683370] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_1_10_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.l T4_10.r T5_0.r suffix759 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.l T4_10.r T5_0.r ([0, 5, 1532993196865352654, 5, 5, 17, 1235527266595763338] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_1_10_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.r T4_10.l T5_0.l suffix766 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.r T4_10.l T5_0.l ([2170855627243385286] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_1_10_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.r T4_10.l T5_0.r suffix767 = some suffix774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.r T4_10.l T5_0.r ([0, 1650325063544344582, 1911137983428153350, 1, 1112914618683929310, 1549244821564871654, 1631484279160475654] ++ tail) = some tail from by
      intro tail
      rfl) suffix774
  | decide +kernel

theorem ok_root_1_10_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.r T4_10.r T5_0.l suffix774 = some suffix775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_6.l T2_8.l T3_1.r T4_10.r T5_0.l ([2549043723564086246] ++ tail) = some tail from by
      intro tail
      rfl) suffix775
  | decide +kernel

theorem ok_root_1_10_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.r T4_10.r T5_0.r suffix775 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.l.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_6.l T2_8.l T3_1.r T4_10.r T5_0.r ([2495519875338825734] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_1_10_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.l T4_10.l T5_0.l suffix776 = some suffix777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.l T4_10.l T5_0.l ([1170941988799551418] ++ tail) = some tail from by
      intro tail
      rfl) suffix777
  | decide +kernel

theorem ok_root_1_10_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.l T4_10.l T5_0.r suffix777 = some suffix778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.l.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.l T4_10.l T5_0.r ([572728764622960066] ++ tail) = some tail from by
      intro tail
      rfl) suffix778
  | decide +kernel

theorem ok_root_1_10_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.l T4_10.r T5_0.l suffix778 = some suffix778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.l T4_10.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix778
  | decide +kernel

theorem ok_root_1_10_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.l T4_10.r T5_0.r suffix778 = some suffix779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.l.v).add T4_10.r.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.l T4_10.r T5_0.r ([1459172708146067114] ++ tail) = some tail from by
      intro tail
      rfl) suffix779
  | decide +kernel

theorem ok_root_1_10_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.r T4_10.l T5_0.l suffix779 = some suffix779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.r T4_10.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix779
  | decide +kernel

theorem ok_root_1_10_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.r T4_10.l T5_0.r suffix779 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.l.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.r T4_10.l T5_0.r ([1531230783513793570] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_1_10_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.r T4_10.r T5_0.l suffix780 = some suffix780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.l.v) T1_6.l T2_8.r T3_1.r T4_10.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix780
  | decide +kernel

theorem ok_root_1_10_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.r T4_10.r T5_0.r suffix780 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_0.r.v) T1_6.l T2_8.r T3_1.r T4_10.r T5_0.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_1_10_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.l T4_10.l T5_0.l suffix781 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_8.l.v).add T3_1.l.v).add T4_10.l.v).add T5_0.l.v) T1_6.r T2_8.l T3_1.l T4_10.l T5_0.l ([0, 799046117386877066, 727384587835012946, 1051027708303112378, 979392558406825874, 1023724996574312354, 2689094142310273646, 1289160246110975970, 1271695860811429418, 482936627967031946, 384381009598085434, 663305024859797906, 806360619262204538, 572727652511643826, 17, 914561359444703538, 997503344580548930, 772675249786320962, 13, 1069754452476360834, 1123137941560768738, 0, 835, 579, 835, 835, 579, 579, 835, 835, 835, 835, 835, 835, 835, 579, 835, 835, 579, 579, 835, 579, 579, 579, 835, 579, 835, 579, 835, 835, 579, 579, 835, 579, 1415669607099619618, 0, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 636379746090736442, 411630867618724394, 708622057897704074, 878584849441127418, 0, 835, 835, 835, 835, 835, 835, 835, 835, 5044739694763566, 835, 835, 835, 9, 835, 835, 835, 835, 835, 835, 835, 835, 579, 835, 835, 5123732724907646, 835, 835, 835, 635012709983788758, 835, 835, 835, 1170958108096928862, 905667882359192322] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_1_10_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.l suffix903 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.l ([691787099724051954] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_1_10_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.r suffix904 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.l.l T4_10.l.l T5_0.r.r ([710232845724939394] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_1_10_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.l suffix905 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.l ([952846258546931250] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_1_10_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.r suffix906 = some suffix907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.l.l T4_10.l.r T5_0.r.r ([980360797853054130] ++ tail) = some tail from by
      intro tail
      rfl) suffix907
  | decide +kernel

theorem ok_root_1_10_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.l suffix907 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.l ([2208098382877028546] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_1_10_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.r suffix908 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.l.r T4_10.l.l T5_0.r.r ([1803619647862255622] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_1_10_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.l suffix909 = some suffix942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.l ([0, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 835, 547, 835, 835, 835, 547, 835, 835] ++ tail) = some tail from by
      intro tail
      rfl) suffix942
  | decide +kernel

theorem ok_root_1_10_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.r suffix942 = some suffix966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.l.v).add T3_1.l.r.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.l T3_1.l.r T4_10.l.r T5_0.r.r ([0, 835, 835, 835, 5, 835, 5, 835, 5, 835, 835, 5, 835, 835, 1, 835, 547, 547, 547, 547, 547, 547, 547, 547] ++ tail) = some tail from by
      intro tail
      rfl) suffix966
  | decide +kernel

theorem ok_root_1_10_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.l suffix966 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.l ([321876229936379850] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_1_10_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.r suffix967 = some suffix968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.l.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.r T3_1.l.l T4_10.l.l T5_0.r.r ([304389910150772306] ++ tail) = some tail from by
      intro tail
      rfl) suffix968
  | decide +kernel

theorem ok_root_1_10_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.l suffix968 = some suffix969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.l.v) T1_6.r.l T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.l ([600861826388850722] ++ tail) = some tail from by
      intro tail
      rfl) suffix969
  | decide +kernel

theorem ok_root_1_10_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.r suffix969 = some suffix970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_8.l.r.v).add T3_1.l.l.v).add T4_10.l.r.v).add T5_0.r.r.v) T1_6.r.l T2_8.l.r T3_1.l.l T4_10.l.r T5_0.r.r ([592461883496199834] ++ tail) = some tail from by
      intro tail
      rfl) suffix970
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_08
