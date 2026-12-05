import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell02_00
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_0.v).add v.v) T1_2 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 2794413207398148882, 0, 3952059325547027790, 0, 4545882453155847942, 4095346568970063142, 3978701579720637814, 3645276877713730654, 4366099400309612086, 4149653647607389422, 4069380501654969886, 3681789459211537486, 0, 3870272141208677178, 520686524422914046, 0, 0, 4609074340670349014, 4608739651703684390, 4609189243847170642, 4204207015156075894, 4204146581139627286, 4609144435593452582, 4150341558207519722, 4609567656729991442, 4610147033985146822, 4285500507202338094, 4610235510270098298, 0, 4608501857157401162, 4608862686297516250, 4609453316765991686, 3924966246995946130, 4610068067632187042, 2056016382220283486, 7733366381096950, 1165124222033337990, 0, 0, 4608815419084756062, 2173189137461709846, 1061160669599936278, 4123286148831675294, 21, 3886613421330449970, 0, 4283819227353573618, 3688455492136970426] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_0.v).add T3_1.v).add v.v) T1_2 T2_0 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix49 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([1972584365281906342] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix50 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix50 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

noncomputable def run_root_1_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_0.v).add T3_1.v).add T4_5.v).add v.v) T1_2 T2_0 T3_1 T4_5 v

theorem ok_root_1_5_0 : run_root_1_5 T5_0 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_5_1 : run_root_1_5 T5_1 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_5_2 : run_root_1_5 T5_2 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_5_3 : run_root_1_5 T5_3 suffix51 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_3 ([0, 4608995432952471542, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_1_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.l T4_5.l T5_4.l suffix56 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.l T4_5.l T5_4.l ([4283930405260873510] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_1_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.l T4_5.l T5_4.r suffix57 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.l T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_1_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.l T4_5.r T5_4.l suffix57 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.l T4_5.r T5_4.l ([0, 4410897610048175422, 4609496038175424014, 4609135287128767838, 4609205895577378670, 4608616472074927774, 4357496528479886894, 4321327062146949118] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_1_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.l T4_5.r T5_4.r suffix65 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.l T4_5.r T5_4.r ([0, 4311466574877736046, 4608721785319005302, 4608286336222214994, 4607917157606432094, 17, 4258056697350626558, 4293680873839054502] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_1_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.r T4_5.l T5_4.l suffix73 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_1_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.r T4_5.l T5_4.r suffix73 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.r T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_1_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.r T4_5.r T5_4.l suffix73 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.r T4_5.r T5_4.l ([3868914779269287934] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_1_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.r T4_5.r T5_4.r suffix74 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.r T4_5.r T5_4.r ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_1_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.l T4_5.l T5_4.l suffix76 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.l T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_1_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.l T4_5.l T5_4.r suffix76 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.l T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_1_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.l T4_5.r T5_4.l suffix76 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.l T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_1_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.l T4_5.r T5_4.r suffix76 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.l T4_5.r T5_4.r ([3933489660446879166] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_1_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.r T4_5.l T5_4.l suffix77 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_1_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.r T4_5.l T5_4.r suffix77 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.r T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_1_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.r T4_5.r T5_4.l suffix77 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.r T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_1_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.r T4_5.r T5_4.r suffix77 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.r T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_1_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.l T4_5.l T5_4.l suffix77 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.l T4_5.l T5_4.l ([0, 4275991931701836990, 4104318584359452238] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_1_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.l T4_5.l T5_4.r suffix80 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.l T4_5.l T5_4.r ([3653320905122352686] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_1_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.l T4_5.r T5_4.l suffix81 = some suffix189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.l T4_5.r T5_4.l ([0, 4609522186363952622, 4483078349513973022, 4609628065645993390, 4609276110650449142, 1, 4491496210569862838, 4609381852006915918, 0, 4609592752769088498, 311, 311, 311, 311, 311, 311, 4555751669618801798, 311, 311, 4456566924490767790, 311, 311, 1119, 311, 311, 311, 1119, 311, 311, 311, 1119, 623, 311, 311, 1119, 311, 311, 4132272567057317246, 4538177074854207318, 4411662869444591134, 3987972660717756238, 1, 4231413442357583870, 4411496027706629406, 4573317467962686718, 4330519555903331486, 4564416173784964214, 4285192962217877174, 4500740904520351398, 4249322906863017462, 0, 1119, 623, 311, 311, 1119, 1119, 311, 311, 1119, 623, 1119, 311, 1119, 623, 311, 311, 1119, 623, 1119, 311, 1119, 1119, 1119, 311, 1119, 623, 1119, 623, 1119, 623, 1119, 311, 4186456500166122878, 4340080538996973166, 4492894788630175246, 3898129366680911750, 3871873560524128254, 0, 623, 1119, 623, 623, 1119, 311, 623, 623, 623, 623, 1119, 623, 623, 1119, 623, 623, 1119, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix189
  | decide +kernel

theorem ok_root_1_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.l T4_5.r T5_4.r suffix189 = some suffix430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.l T4_5.r T5_4.r ([0, 4383638518242155582, 4329217091045415762, 4608871404916956162, 4608422770245425874, 4445787313780129166, 4427042883103870006, 0, 311, 17, 311, 311, 311, 311, 311, 4609434242899196842, 4609056097184643738, 311, 311, 4609108770294373510, 311, 311, 311, 623, 311, 311, 311, 311, 311, 311, 623, 623, 311, 311, 311, 623, 311, 311, 4607266350712367906, 4041866323352804502, 13, 4312187853943282910, 4248768023689673642, 3933357719780683278, 3914771575799680206, 0, 311, 4537543757255990202, 311, 311, 4285773186169715878, 623, 623, 311, 311, 623, 623, 311, 311, 623, 623, 623, 623, 623, 623, 623, 623, 0, 4609187961153190546, 4608669043376626418, 623, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 4464870437415205894, 4401441810959571722, 4609065022126300050, 4608642767135537738, 4446007216289897806, 4427253998110628802, 0, 623, 623, 311, 311, 311, 623, 311, 311, 623, 623, 311, 311, 623, 623, 311, 311, 623, 623, 311, 311, 623, 623, 311, 311, 623, 623, 311, 311, 623, 623, 311, 311, 0, 623, 623, 311, 623, 623, 311, 17, 623, 623, 311, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 311, 623, 4087034261113896062, 4023658411224726410, 4384394981679750326, 4311941563892374378, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 3860869117902023838, 0, 623, 623, 311, 311, 623, 623, 311, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 311, 311, 623, 623, 623, 623, 623, 623, 623, 623, 0, 623, 623, 623, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix430
  | decide +kernel

theorem ok_root_1_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.r T4_5.l T5_4.l suffix430 = some suffix431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.r T4_5.l T5_4.l ([2270198356998983678] ++ tail) = some tail from by
      intro tail
      rfl) suffix431
  | decide +kernel

theorem ok_root_1_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.r T4_5.l T5_4.r suffix431 = some suffix432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.r T4_5.l T5_4.r ([2413935253310754246] ++ tail) = some tail from by
      intro tail
      rfl) suffix432
  | decide +kernel

theorem ok_root_1_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.r T4_5.r T5_4.l suffix432 = some suffix485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.r T4_5.r T5_4.l ([0, 3459200786432856062, 3483060621154443262, 3635017441082552318, 1179950654495407742, 2776479264275058686, 1, 3009122487827025918, 1960585922778071038, 0, 1119, 1119, 311, 311, 1119, 1119, 311, 1119, 1119, 311, 1119, 1119, 311, 1119, 1119, 1119, 311, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 311, 1119, 1119, 1119, 175647998459625134, 6152004383428478, 4846034680610254, 1, 1, 0, 311, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 6776264877858174] ++ tail) = some tail from by
      intro tail
      rfl) suffix485
  | decide +kernel

theorem ok_root_1_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.r T4_5.r T5_4.r suffix485 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_2.r T2_0.l T3_1.r T4_5.r T5_4.r ([0, 3170539793123446006, 2895821077528239578, 17, 17, 0, 3335276581895655422, 3941916318257762198, 311, 311, 311, 311, 2687695508043329534, 3020350277704568830, 3053446090811747678, 2918338291568413966, 2774223464354138682, 0, 1119, 1119, 311, 311, 1119, 311, 1119, 623, 311, 311, 1119, 17, 311, 311, 1119, 1119, 311, 311, 1119, 1119, 311, 311, 623, 623, 311, 311, 1119, 1119, 311, 311, 0, 623, 311, 311, 17, 311, 623, 623, 311, 623, 17, 311, 1112396438063483658, 905231323054111298, 17, 2324935863611297790, 2513013951409941950, 0, 623, 623, 311, 311, 1119, 4713359014059710, 311, 311, 623, 623, 623, 311, 800473301438262822, 2112902483808145406, 623, 623, 311, 311, 1119, 623, 311, 311, 623, 623, 623, 623, 623, 1119, 623, 0, 623, 623, 311, 623, 17, 311, 17, 623, 623, 623, 623, 623, 623, 623, 623, 311, 623, 623, 623, 311, 623, 623, 623, 623, 623, 623, 623, 623, 623, 5712080224590966, 256713071026444970] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_1_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.l T4_5.l T5_4.l suffix612 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.l T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_1_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.l T4_5.l T5_4.r suffix612 = some suffix613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.l T4_5.l T5_4.r ([3190457295445929182] ++ tail) = some tail from by
      intro tail
      rfl) suffix613
  | decide +kernel

theorem ok_root_1_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.l T4_5.r T5_4.l suffix613 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.l T4_5.r T5_4.l ([0, 4151017040524000950, 3511682209709629438] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_1_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.l T4_5.r T5_4.r suffix616 = some suffix676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.l T4_5.r T5_4.r ([0, 4024370893668924758, 13, 3871230913623961414, 3834603983076683134, 13, 13, 4051515636819123542, 3979088607344311302, 3501847783794675366, 3492304023503383846, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 3502621864655687678, 3502006113251184142] ++ tail) = some tail from by
      intro tail
      rfl) suffix676
  | decide +kernel

theorem ok_root_1_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.r T4_5.l T5_4.l suffix676 = some suffix676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix676
  | decide +kernel

theorem ok_root_1_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.r T4_5.l T5_4.r suffix676 = some suffix676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.r T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix676
  | decide +kernel

theorem ok_root_1_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.r T4_5.r T5_4.l suffix676 = some suffix678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_2.r T2_0.r T3_1.r T4_5.r T5_4.l ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix678
  | decide +kernel

theorem ok_root_1_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.r T4_5.r T5_4.r suffix678 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.r.v).add T3_1.r.v).add T4_5.r.v).add T5_4.r.v) T1_2.r T2_0.r T3_1.r T4_5.r T5_4.r ([0, 2578522945930326014, 2811618956746600446, 2135938172828553214, 0, 623, 623, 800464479575428686, 623, 623, 623, 1119, 623, 623, 623, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 6925618062294382, 5896519030422646, 2119349040547254270] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_1_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_0.v).add T3_1.v).add T4_5.v).add T5_4.v) T1_2 T2_0 T3_1 T4_5 T5_4 suffix55 = some suffix715 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_0 T3_1 T4_5 T5_4 suffix56 = some suffix715
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix76)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix73)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix57)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix57)
            · exact ok_root_1_5_4_b0
            · exact ok_root_1_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix65)
            · exact ok_root_1_5_4_b2
            · exact ok_root_1_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix73)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix73)
            · exact ok_root_1_5_4_b4
            · exact ok_root_1_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
            · exact ok_root_1_5_4_b6
            · exact ok_root_1_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix76)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix76)
            · exact ok_root_1_5_4_b8
            · exact ok_root_1_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix76)
            · exact ok_root_1_5_4_b10
            · exact ok_root_1_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
            · exact ok_root_1_5_4_b12
            · exact ok_root_1_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
            · exact ok_root_1_5_4_b14
            · exact ok_root_1_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix612)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix81)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix80)
            · exact ok_root_1_5_4_b16
            · exact ok_root_1_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix189)
            · exact ok_root_1_5_4_b18
            · exact ok_root_1_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix431)
            · exact ok_root_1_5_4_b20
            · exact ok_root_1_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix485)
            · exact ok_root_1_5_4_b22
            · exact ok_root_1_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix612)
            · exact ok_root_1_5_4_b24
            · exact ok_root_1_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
            · exact ok_root_1_5_4_b26
            · exact ok_root_1_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
            · exact ok_root_1_5_4_b28
            · exact ok_root_1_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix678)
            · exact ok_root_1_5_4_b30
            · exact ok_root_1_5_4_b31

theorem ok_root_1_5_5 : run_root_1_5 T5_5 suffix715 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_5 ([0, 4291934902026177790, 3517834684486413590, 0, 17, 4221385786501892722, 4328385860540631802, 4608198590610757842, 3985708261748345242, 4183884521006458898, 13, 4293557729874749970, 3905293786281470770, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 0, 17, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 17, 0, 3834076218149940194, 13, 3509843433510030290, 0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 3860636021781490130, 13, 0, 2549042310233681334, 58554408350186242, 2397480712831217662] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_1_5_6 : run_root_1_5 T5_6 suffix781 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_1_5_7 : run_root_1_5 T5_7 suffix781 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_1_5_8 : run_root_1_5 T5_8 suffix781 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_1_5_9 : run_root_1_5 T5_9 suffix781 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_1_5_10 : run_root_1_5 T5_10 suffix781 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_1_5_11 : run_root_1_5 T5_11 suffix781 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix51 = some suffix781 := by
  have h12 : allH [] run_root_1_5 suffix781 = some suffix781 := rfl
  have h11 := prepend (f := run_root_1_5) ok_root_1_5_11 h12
  have h10 := prepend (f := run_root_1_5) ok_root_1_5_10 h11
  have h9 := prepend (f := run_root_1_5) ok_root_1_5_9 h10
  have h8 := prepend (f := run_root_1_5) ok_root_1_5_8 h9
  have h7 := prepend (f := run_root_1_5) ok_root_1_5_7 h8
  have h6 := prepend (f := run_root_1_5) ok_root_1_5_6 h7
  have h5 := prepend (f := run_root_1_5) ok_root_1_5_5 h6
  have h4 := prepend (f := run_root_1_5) ok_root_1_5_4 h5
  have h3 := prepend (f := run_root_1_5) ok_root_1_5_3 h4
  have h2 := prepend (f := run_root_1_5) ok_root_1_5_2 h3
  have h1 := prepend (f := run_root_1_5) ok_root_1_5_1 h2
  have h0 := prepend (f := run_root_1_5) ok_root_1_5_0 h1
  exact h0

noncomputable def run_root_1_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_0.v).add T3_1.v).add T4_6.v).add v.v) T1_2 T2_0 T3_1 T4_6 v

theorem ok_root_1_6_0 : run_root_1_6 T5_0 suffix781 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_1_6_1 : run_root_1_6 T5_1 suffix781 = some suffix782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_1 ([6873345803632454] ++ tail) = some tail from by
      intro tail
      rfl) suffix782
  | decide +kernel

theorem ok_root_1_6_2 : run_root_1_6 T5_2 suffix782 = some suffix783 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_2 ([2146100639384485886] ++ tail) = some tail from by
      intro tail
      rfl) suffix783
  | decide +kernel

theorem ok_root_1_6_3 : run_root_1_6 T5_3 suffix783 = some suffix789 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_3 ([0, 4564136092127174654, 3726317697644293630, 3943105786456055350, 3154844802530205462, 3173061597078875318] ++ tail) = some tail from by
      intro tail
      rfl) suffix789
  | decide +kernel

theorem ok_root_1_6_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.l T4_6.l T5_4.l suffix790 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.l T4_6.l T5_4.l ([0, 4609619518174739918, 4609267580409380078, 4609426270542224478, 4609399812897783566, 4608854404220182006, 4609118711742848294, 4609909325069483694, 9, 4393666491313815550, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_1_6_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.l T4_6.l T5_4.r suffix801 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.l T4_6.l T5_4.r ([0, 4608862900496006074, 4608431883855813170, 21, 21, 4607417259913628570, 4607442710122801714, 4607980871102916918, 4607773832758581022, 4609487010146188646, 4537007195640781770, 4609698536882838710, 21, 4609170513477902078, 4608414033279954102, 4609540489917398526, 4608085483542649030] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_1_6_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.l T4_6.r T5_4.l suffix818 = some suffix819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.l T4_6.r T5_4.l ([4609075734878600582] ++ tail) = some tail from by
      intro tail
      rfl) suffix819
  | decide +kernel

theorem ok_root_1_6_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.l T4_6.r T5_4.r suffix819 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.l T4_6.r T5_4.r ([0, 21, 4608846488436431346, 21, 21, 9, 4609250799151024498] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_1_6_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.r T4_6.l T5_4.l suffix826 = some suffix827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.r T4_6.l T5_4.l ([4166724769457794902] ++ tail) = some tail from by
      intro tail
      rfl) suffix827
  | decide +kernel

theorem ok_root_1_6_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.r T4_6.l T5_4.r suffix827 = some suffix834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.r T4_6.l T5_4.r ([0, 3742497451670334598, 4192857929048501210, 17, 3482735173653368830, 3370770349147786750, 4264915212989738214] ++ tail) = some tail from by
      intro tail
      rfl) suffix834
  | decide +kernel

theorem ok_root_1_6_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.r T4_6.r T5_4.l suffix834 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_2.l T2_0.l T3_1.r T4_6.r T5_4.l ([3699234759157558250] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_1_6_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.r T4_6.r T5_4.r suffix835 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_2.l T2_0.l T3_1.r T4_6.r T5_4.r ([4319794981526374962] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_1_6_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.l T4_6.l T5_4.l suffix836 = some suffix837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.l T4_6.l T5_4.l ([4150358504518356646] ++ tail) = some tail from by
      intro tail
      rfl) suffix837
  | decide +kernel

theorem ok_root_1_6_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.l T4_6.l T5_4.r suffix837 = some suffix838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.l.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.l T4_6.l T5_4.r ([4028201847846390998] ++ tail) = some tail from by
      intro tail
      rfl) suffix838
  | decide +kernel

theorem ok_root_1_6_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.l T4_6.r T5_4.l suffix838 = some suffix838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.l T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix838
  | decide +kernel

theorem ok_root_1_6_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.l T4_6.r T5_4.r suffix838 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.l.v).add T4_6.r.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.l T4_6.r T5_4.r ([4145740877805472062] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_1_6_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.r T4_6.l T5_4.l suffix839 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.r T4_6.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_1_6_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.r T4_6.l T5_4.r suffix839 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.l.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.r T4_6.l T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_1_6_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.r T4_6.r T5_4.l suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.l.v) T1_2.l T2_0.r T3_1.r T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_1_6_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.r T4_6.r T5_4.r suffix840 = some suffix841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_1.r.v).add T4_6.r.v).add T5_4.r.v) T1_2.l T2_0.r T3_1.r T4_6.r T5_4.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix841
  | decide +kernel

theorem ok_root_1_6_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.l T4_6.l T5_4.l suffix841 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_1.l.v).add T4_6.l.v).add T5_4.l.v) T1_2.r T2_0.l T3_1.l T4_6.l T5_4.l ([0, 4528669211748212006, 4609399607879965806, 4474723125178670246, 4609540705877097426, 4609584591223692982, 4382686699160731646, 4609769725394722302, 4608390902460386330, 4556358942342520646, 4610023743190916694, 4610208873075310046, 4043001824495017982, 4357822446758748158, 9, 4583389833397059582, 4267548660763466774, 4492473323858435002, 5, 4447552041639746306, 4231467237149515054, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 1119, 311, 311, 311, 311, 311, 311, 311, 4240615525794716782, 0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 4259104110093016558, 4484037509193407894, 4421119485008682206, 3989226961485561854, 0, 1119, 311, 311, 311, 311, 311, 311, 311, 4214960237905534934, 623, 4251103461266956286, 311, 1, 311, 3309922134419783670, 311, 1119, 311, 1119, 311, 1119, 311, 311, 311, 1119, 623, 4187938846333214558, 4313793294103486126, 1119, 623, 1119, 311, 4106576011636776878, 4394445555162423038] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_1_6_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.l suffix963 = some suffix964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.l ([4609003732624415538] ++ tail) = some tail from by
      intro tail
      rfl) suffix964
  | decide +kernel

theorem ok_root_1_6_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.r suffix964 = some suffix965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.l.l T4_6.l.l T5_4.r.r ([4608563928447613346] ++ tail) = some tail from by
      intro tail
      rfl) suffix965
  | decide +kernel

theorem ok_root_1_6_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.l suffix965 = some suffix966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.l ([4609153652501166658] ++ tail) = some tail from by
      intro tail
      rfl) suffix966
  | decide +kernel

theorem ok_root_1_6_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.r suffix966 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.l.l T4_6.l.r T5_4.r.r ([4608731474907920466] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_1_6_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.l suffix967 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_1_6_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.r suffix1000 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.l.r T4_6.l.l T5_4.r.r ([0, 311, 311, 311, 311, 17, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

theorem ok_root_1_6_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.l suffix1026 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.l ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_1_6_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.r suffix1059 = some suffix1083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.l T3_1.l.r T4_6.l.r T5_4.r.r ([0, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311, 311] ++ tail) = some tail from by
      intro tail
      rfl) suffix1083
  | decide +kernel

theorem ok_root_1_6_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.l suffix1083 = some suffix1084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.l ([4609583844654775542] ++ tail) = some tail from by
      intro tail
      rfl) suffix1084
  | decide +kernel

theorem ok_root_1_6_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.r suffix1084 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.l.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.l.l T4_6.l.l T5_4.r.r ([4609135192958565218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_1_6_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.l suffix1085 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.l.v) T1_2.r.l T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.l ([4609777796427185198] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_1_6_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.r suffix1086 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_6.l.r.v).add T5_4.r.r.v) T1_2.r.l T2_0.l.r T3_1.l.l T4_6.l.r T5_4.r.r ([4609320365876558386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_00
