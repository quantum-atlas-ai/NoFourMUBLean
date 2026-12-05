import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell04_08
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_8.v).add v.v) T1_4 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix1 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([9, 3017418865952278146, 9, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix5 = some suffix21 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 3562355292464175122, 3589377087896951098, 3188556166834649842, 2991633480508653574, 0, 17, 0, 0, 3625405859172590602, 3706470661163820274, 3553348522932295450, 0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix21
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix21 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 4175381687436541958, 3751929497033888954, 3581755805618348038, 3762453412449996806, 0, 3940657953221371018, 3787535883692398346, 3652427439370262666, 3724907443851892738, 3805549964407544114, 3797211783124665062, 4012716010327221650, 4211648502520164966, 4300964030732227986, 0, 0, 4085485573341451890, 2821332288386924550, 1630835116319088646, 0, 0, 3932073189938200582, 3387049965633659830, 3387621712342233454, 3526679146544493602, 3333873185033208062, 0, 3796542790655738906, 3616399020224841322, 3562980621634184006] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix53 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([4607727772690547086, 0, 0, 1, 3474442662857916422, 4275160630993346566, 0, 0, 4392640734655574022, 4402597349189227198, 4419741230498321922, 2758123954301886470, 1, 2695654032871227398, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix68 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([1, 1, 4609921122385167222, 21, 1, 4211981160313905158, 4247895445032378374, 4210872732266792202, 2839752039904133126, 2542646397764149254] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix78 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2128305968313655302, 2173649840534945798, 3717258094223114246, 21, 9, 21, 21, 1, 3870336045344710662, 4537150666353075562, 3897269894380587786] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix89 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([7366176434360326, 0, 1759089818122149894, 0, 1948900288155697158, 1, 3798164497569505286, 4500061865830785030, 21, 21, 4491761437391199186, 3745325642349602666, 0, 0, 21, 3634411799548406854, 0, 0, 4607277304063371458, 3823563154934090442, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_8.v).add T3_8.v).add v.v) T1_4 T2_8 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix110 = some suffix112 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([8003150325207062, 621239130360803334] ++ tail) = some tail from by
      intro tail
      rfl) suffix112
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix112 = some suffix112 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix112
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix112 = some suffix112 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix112
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix112 = some suffix112 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix112
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix112 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([4303611663256004490, 3925784764807650122] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix114 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([4069830609222111238, 0, 21, 4609540302413320310, 0, 21, 4607531611159706074, 4609249902896546574, 4608783942467733346, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_8.v).add T4_7.v).add v.v) T1_4 T2_8 T3_8 T4_7 v

theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix124 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix124 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix124 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix124 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_3 ([0, 4608943433765311094, 4267373017768873990, 3961278437543661574] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_8_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_8.l T4_7.l T5_4.l suffix129 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_8.l T4_7.l T5_4.l ([4607663921085547238] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_8_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_8.l T4_7.l T5_4.r suffix130 = some suffix131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_8.l T4_7.l T5_4.r ([3994699735370868618] ++ tail) = some tail from by
      intro tail
      rfl) suffix131
  | decide +kernel

theorem ok_root_8_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_8.l T4_7.r T5_4.l suffix131 = some suffix131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_8.l T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix131
  | decide +kernel

theorem ok_root_8_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_8.l T4_7.r T5_4.r suffix131 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_8.l T4_7.r T5_4.r ([3841577588072449778] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_8_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_8.r T4_7.l T5_4.l suffix132 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.l T3_8.r T4_7.l T5_4.l ([4194664668145463302] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_8.r T4_7.l T5_4.r suffix133 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.l T3_8.r T4_7.l T5_4.r ([4607839371539088054] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_8_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_8.r T4_7.r T5_4.l suffix134 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.l T3_8.r T4_7.r T5_4.l ([3888446891246104582] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_8_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_8.r T4_7.r T5_4.r suffix135 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.l T3_8.r T4_7.r T5_4.r ([4607532134904602798] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_8_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_8.l T4_7.l T5_4.l suffix136 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_8.l T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_8_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_8.l T4_7.l T5_4.r suffix136 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_8.l T4_7.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_8_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_8.l T4_7.r T5_4.l suffix136 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_8.l T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_8_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_8.l T4_7.r T5_4.r suffix136 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_8.l T4_7.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_8_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_8.r T4_7.l T5_4.l suffix136 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_8.r T3_8.r T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_8_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_8.r T4_7.l T5_4.r suffix136 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_8.r T3_8.r T4_7.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_8_7_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_8.r T4_7.r T5_4.l suffix136 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_8.r T3_8.r T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_8_7_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_8.r T4_7.r T5_4.r suffix136 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_8.r T3_8.r T4_7.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_8_7_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_8.l T4_7.l T5_4.l suffix136 = some suffix144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_8.l T4_7.l T5_4.l ([0, 21, 21, 21, 21, 21, 21, 4608042367489737422] ++ tail) = some tail from by
      intro tail
      rfl) suffix144
  | decide +kernel

theorem ok_root_8_7_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.l T3_8.l T4_7.l T5_4.r suffix144 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.l T3_8.l T4_7.l T5_4.r ([0, 21, 21, 4039736049681131594, 21, 4057750747907778658, 3625405235663702714, 21, 4264915688025856650, 4607268621018654242, 3958671333638756882, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_8_7_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_8.l T4_7.r T5_4.l suffix157 = some suffix160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_8.l T4_7.r T5_4.l ([0, 4607858095835902262, 4607946253617582630] ++ tail) = some tail from by
      intro tail
      rfl) suffix160
  | decide +kernel

theorem ok_root_8_7_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.l T3_8.l T4_7.r T5_4.r suffix160 = some suffix173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.l T3_8.l T4_7.r T5_4.r ([0, 4508110641900954682, 3895621135988721626, 4382010293907256310, 3778527824288393090, 3841578390186772626, 3431750747452762818, 4391017317306811906, 3679448576944515554, 4003831541983884866, 3431751073317095914, 4264916493816604194, 3742498928979347738] ++ tail) = some tail from by
      intro tail
      rfl) suffix173
  | decide +kernel

theorem ok_root_8_7_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_8.r T4_7.l T5_4.l suffix173 = some suffix190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.l T3_8.r T4_7.l T5_4.l ([0, 21, 21, 21, 21, 1, 4104935508586471430, 21, 21, 4257961533318041606, 4608793643672625278, 21, 4519503340340199430, 3979160174092980230, 4222195996965175302, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix190
  | decide +kernel

theorem ok_root_8_7_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.l T3_8.r T4_7.l T5_4.r suffix190 = some suffix305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.l T3_8.r T4_7.l T5_4.r ([0, 21, 21, 4608068267224162902, 4607338544163505666, 21, 4608889873320509446, 4608305178403824494, 21, 21, 21, 4608388706634122402, 4607733716167604490, 0, 895, 21, 895, 21, 895, 21, 895, 1127, 895, 895, 895, 21, 895, 895, 571, 571, 895, 895, 895, 571, 895, 895, 895, 895, 895, 895, 895, 895, 0, 21, 367, 367, 367, 21, 367, 367, 367, 21, 21, 21, 21, 21, 367, 21, 3769950703523470098, 367, 367, 4607944668041574178, 3833440336349239850, 367, 367, 21, 21, 895, 3922642580097382962, 21, 21, 895, 4273922965017565610, 4609276154587538030, 4581770952731825834, 0, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 21, 21, 21, 1127, 21, 21, 1127, 1127, 895, 4609047679808963182, 895, 895, 1127, 1127, 1127, 1127, 895, 895, 895, 895, 21, 21, 895, 1127, 4608476380413302114, 21, 21, 4400023874277562370, 21, 4608529718753493462, 4607830799315490274] ++ tail) = some tail from by
      intro tail
      rfl) suffix305
  | decide +kernel

theorem ok_root_8_7_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_8.r T4_7.r T5_4.l suffix305 = some suffix321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_8.r T4_7.r T5_4.l ([0, 4311459852098703366, 4140367449880514566, 3951787110573371398, 3825677868134035462, 4077536391417827334, 4068889925560774662, 4428676604414586886, 4158549222380982278, 3826055747938283526, 3987991717565648902, 3690983303813705734, 3780853003435077638, 4608306396150304854, 4167713885323857926, 3996603916706205702] ++ tail) = some tail from by
      intro tail
      rfl) suffix321
  | decide +kernel

theorem ok_root_8_7_4_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.l suffix322 = some suffix323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.l ([4607936771935502694] ++ tail) = some tail from by
      intro tail
      rfl) suffix323
  | decide +kernel

theorem ok_root_8_7_4_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.r suffix323 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.r ([4526124663408780586] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_8_7_4_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.l suffix324 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.l ([4607822937376280702] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_8_7_4_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.r suffix325 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.r ([4327966717187089562] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_8_7_4_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.l suffix326 = some suffix327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.l ([4329632031222693894] ++ tail) = some tail from by
      intro tail
      rfl) suffix327
  | decide +kernel

theorem ok_root_8_7_4_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.r suffix327 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.r ([4608103323099333174] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

theorem ok_root_8_7_4_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.l suffix328 = some suffix329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.l ([4113450907770982406] ++ tail) = some tail from by
      intro tail
      rfl) suffix329
  | decide +kernel

theorem ok_root_8_7_4_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.r suffix329 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.r ([4607910332452217094] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_8_7_4_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.l suffix330 = some suffix331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix331
  | decide +kernel

theorem ok_root_8_7_4_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.r suffix331 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.r ([4192858565785617962] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_8_7_4_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.l suffix332 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_8_7_4_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.r suffix332 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.r ([4057750851364685266] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_8_7_4_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.l suffix333 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.l ([4599245974734102534] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_8_7_4_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.r suffix334 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.r ([4607497079799743334] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_8_7_4_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.l suffix335 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.l T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.l ([4383082391928852486] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_8_7_4_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.r suffix336 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.l T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.r ([4607304003337085574] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_8_7_4_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.l suffix337 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.l ([0, 571, 367, 571, 367, 895, 367, 571, 367, 895, 21, 21, 4580168442189456222, 895, 21, 4608112916815769614, 4607682080324289006, 571, 571, 571, 571, 571, 571, 571, 367, 895, 571, 571, 571, 895, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_8_7_4_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.r suffix370 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 21, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 571, 367, 571, 367, 571, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_8_7_4_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.l suffix403 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.l ([0, 571, 571, 4157710127111073998, 571, 571, 367, 4041165576049840134, 571, 4607542118946664670, 4436053610000679758, 4300946007076893518, 4464015646823690246, 4607568134263538022, 4337932801056378886, 4607445464994246878, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_8_7_4_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.r suffix434 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 4021722376006993426, 367, 3895621886560192018, 367, 367, 367, 4282931274310165510, 367, 367, 367, 367, 367, 367, 367, 367, 367, 571, 367, 571, 367, 367, 367, 571, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_8_7_4_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.l suffix467 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.l ([0, 1127, 1127, 1127, 367, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 459, 1127, 571, 571, 571, 571, 1127, 1127, 459, 571, 895, 895, 895, 571, 459, 1127, 459, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_8_7_4_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.r suffix500 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 1127, 367, 367, 367, 1127, 367, 1127, 367, 367, 367, 367, 367, 367, 367, 367, 367, 571, 367, 367, 367, 1127, 367, 571, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_8_7_4_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.l suffix533 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.l ([0, 1127, 571, 1127, 571, 1127, 1127, 1127, 1127, 1127, 1127, 4086280359819833350, 1127, 459, 1127, 1127, 1127, 571, 571, 571, 571, 459, 571, 1127, 571, 571, 571, 1127, 571, 459, 459, 459, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_8_7_4_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.r suffix566 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 4607480233555026326, 367, 1127, 367, 1127, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 571, 367, 571, 367, 571, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_8_7_4_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.l suffix599 = some suffix600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.l ([4607532658235728726] ++ tail) = some tail from by
      intro tail
      rfl) suffix600
  | decide +kernel

theorem ok_root_8_7_4_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.r suffix600 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.r ([4102786701969450938] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_8_7_4_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.l suffix601 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.l ([4607322251064324806] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_8_7_4_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.r suffix602 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.r ([3850585538744420258] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_8_7_4_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.l suffix603 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.l ([4608363099222294734] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_8_7_4_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.r suffix604 = some suffix633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.r ([0, 21, 21, 4607453288002970478, 4382009630244783650, 1127, 21, 1127, 1127, 21, 21, 21, 21, 895, 4400023805897578458, 4607339059019007058, 4201865748220483482, 1127, 1127, 1127, 1127, 21, 21, 21, 4120801032103167866, 21, 21, 4607620199198057334, 4499103074791507522] ++ tail) = some tail from by
      intro tail
      rfl) suffix633
  | decide +kernel

theorem ok_root_8_7_4_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.l suffix633 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_4.r.r T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.l ([4527197777111969798] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_8_7_4_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.r suffix634 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_4.r.r T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.r ([0, 4607321681179222782, 4237894699456259570, 4589175731588326046, 4102786980782196178, 1127, 1127, 1127, 4571161028823376830, 21, 4120801160633919050, 4391017348092879790, 4003707780423624250, 4607550079201747542, 4472081674164397266, 4607427259897831918, 4336973951228904634, 571, 367, 571, 571, 1127, 1127, 1127, 571, 4373002833887306930, 3958671702813517674, 4201866386813109442, 3805549585629947762, 4607462255618081534, 4300945017122752034, 4607278000951050894, 4111794162991089186] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_8_7_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.l T3_8.r T4_7.r T5_4.r suffix321 = some suffix667 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_8.l T3_8.r T4_7.r T5_4.r suffix322 = some suffix667
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix337)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix330)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix326)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix323)
            · exact ok_root_8_7_4_b23_b0
            · exact ok_root_8_7_4_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
            · exact ok_root_8_7_4_b23_b2
            · exact ok_root_8_7_4_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix327)
            · exact ok_root_8_7_4_b23_b4
            · exact ok_root_8_7_4_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix329)
            · exact ok_root_8_7_4_b23_b6
            · exact ok_root_8_7_4_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
            · exact ok_root_8_7_4_b23_b8
            · exact ok_root_8_7_4_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
            · exact ok_root_8_7_4_b23_b10
            · exact ok_root_8_7_4_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix334)
            · exact ok_root_8_7_4_b23_b12
            · exact ok_root_8_7_4_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_8_7_4_b23_b14
            · exact ok_root_8_7_4_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix467)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix370)
            · exact ok_root_8_7_4_b23_b16
            · exact ok_root_8_7_4_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix434)
            · exact ok_root_8_7_4_b23_b18
            · exact ok_root_8_7_4_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
            · exact ok_root_8_7_4_b23_b20
            · exact ok_root_8_7_4_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix566)
            · exact ok_root_8_7_4_b23_b22
            · exact ok_root_8_7_4_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix603)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix600)
            · exact ok_root_8_7_4_b23_b24
            · exact ok_root_8_7_4_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
            · exact ok_root_8_7_4_b23_b26
            · exact ok_root_8_7_4_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
            · exact ok_root_8_7_4_b23_b28
            · exact ok_root_8_7_4_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
            · exact ok_root_8_7_4_b23_b30
            · exact ok_root_8_7_4_b23_b31

theorem ok_root_8_7_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_8.l T4_7.l T5_4.l suffix667 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_8.l T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_8_7_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_8.l T4_7.l T5_4.r suffix667 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_8.l T4_7.l T5_4.r ([4336973745086531610] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_8_7_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_8.l T4_7.r T5_4.l suffix668 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_8.l T4_7.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_8_7_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_8.l T4_7.r T5_4.r suffix668 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_8.l T4_7.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_8_7_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_8.r T4_7.l T5_4.l suffix668 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_8.r T4_7.l T5_4.l ([4608829291925954582] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_8_7_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_8.r T4_7.l T5_4.r suffix669 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_8.r T4_7.l T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_8_7_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_8.r T4_7.r T5_4.l suffix670 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_8.r T4_7.r T5_4.l ([4284641079442006022] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_8_7_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_8.r T4_7.r T5_4.r suffix671 = some suffix676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_8.r T4_7.r T5_4.r ([0, 21, 4526124895613257082, 4607787933694296278, 4237894939714553194] ++ tail) = some tail from by
      intro tail
      rfl) suffix676
  | decide +kernel

theorem ok_root_8_7_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_8.v).add T4_7.v).add T5_4.v) T1_4 T2_8 T3_8 T4_7 T5_4 suffix128 = some suffix676 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_8 T3_8 T4_7 T5_4 suffix129 = some suffix676
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix132)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix130)
            · exact ok_root_8_7_4_b0
            · exact ok_root_8_7_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix131)
            · exact ok_root_8_7_4_b2
            · exact ok_root_8_7_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix133)
            · exact ok_root_8_7_4_b4
            · exact ok_root_8_7_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix135)
            · exact ok_root_8_7_4_b6
            · exact ok_root_8_7_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
            · exact ok_root_8_7_4_b8
            · exact ok_root_8_7_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
            · exact ok_root_8_7_4_b10
            · exact ok_root_8_7_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
            · exact ok_root_8_7_4_b12
            · exact ok_root_8_7_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix136)
            · exact ok_root_8_7_4_b14
            · exact ok_root_8_7_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix173)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix144)
            · exact ok_root_8_7_4_b16
            · exact ok_root_8_7_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix160)
            · exact ok_root_8_7_4_b18
            · exact ok_root_8_7_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix190)
            · exact ok_root_8_7_4_b20
            · exact ok_root_8_7_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix321)
            · exact ok_root_8_7_4_b22
            · exact ok_root_8_7_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_8_7_4_b24
            · exact ok_root_8_7_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
            · exact ok_root_8_7_4_b26
            · exact ok_root_8_7_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_8_7_4_b28
            · exact ok_root_8_7_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix671)
            · exact ok_root_8_7_4_b30
            · exact ok_root_8_7_4_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_08
