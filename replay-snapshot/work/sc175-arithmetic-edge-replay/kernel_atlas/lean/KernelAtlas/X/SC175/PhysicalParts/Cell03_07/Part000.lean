import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell03_07
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_7.v).add v.v) T1_3 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([9, 6923512983164594, 9, 1235606046029727242, 1062855069730085158] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 5558047168801794, 0, 0, 0, 1171390837905422114, 1290916196780671302, 0, 1903773605061333990, 9, 0, 1587052718155888114, 1380187121456771766, 1740764563877393222, 2314935715550459378, 0, 1992939935730656506, 747604628638857278, 9, 0, 17, 2278828731046288362, 0, 2246055972427408706, 9, 0, 0, 2533987281705956214, 2750063306879902874, 2314855757003745134, 3377705071292279130, 0, 9, 9, 0, 995490826990868618, 1513773794843044170, 17, 3143633902657084338, 2748990381828319610, 0, 3634947495387724178, 17, 9, 17, 0, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_7.v).add T3_2.v).add v.v) T1_3 T2_7 T3_2 v L5

noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_7.v).add T3_2.v).add T4_0.v).add v.v) T1_3 T2_7 T3_2 T4_0 v

theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix55 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_0 ([0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix58 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_1 ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix59 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_2 ([2305850493087493190] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix60 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_3 ([1549246748982738182] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix61 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix61 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix61 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_2_0_7 : run_root_2_0 T5_7 suffix61 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix61 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix61 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_2_0_10 : run_root_2_0 T5_10 suffix62 = some suffix270 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_10 ([0, 0, 4607847545821308250, 2912597513195070382, 0, 13, 4608695818791469430, 3389952685648052454, 4087052472180154374, 13, 2867200877655770978, 0, 3618703881805243978, 4400304328163006610, 3307578091584706914, 3616986525801126594, 4030728885686737234, 0, 2813597486527366330, 2795754611685335934, 2633471093886477906, 2552630600689558762, 3227840691633922734, 0, 3299528849831838770, 0, 131, 131, 131, 131, 131, 131, 131, 131, 71, 71, 131, 131, 71, 71, 71, 71, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 4302407124246271530, 3182813491168412262, 0, 131, 131, 131, 131, 3619372787492102150, 131, 3808549999716548614, 451, 71, 71, 71, 71, 71, 71, 71, 71, 4204049408845152262, 131, 4384254580429717510, 4608511878042181958, 3862075015623892998, 4266643149304782854, 3997226667396939782, 4428798780961644550, 131, 71, 4573264812953174198, 131, 4006163609501188102, 131, 4177370352171008006, 4608757966766751878, 3200713540535378886, 4249172645014061710, 3200317717212161714, 0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 131, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 3272384107233884034, 3878875910945986906, 0, 71, 71, 2759602669678019882, 71, 207, 71, 207, 71, 71, 71, 71, 71, 71, 71, 71, 71, 207, 71, 71, 207, 71, 207, 207, 207, 71, 9, 71, 207, 71, 207, 71, 0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 3011597540792255858, 3960766656515372490, 4438139171816628446, 4607654903300940766, 3871310355416883206, 4608441663766167622, 4608687409287061862, 4104372263901467866, 4490095687169988338, 4571415077911074770, 4240341445206024326, 4607892397812515598, 3907277305442657014, 4608252402398667810, 3771949413909694258, 4607672744830108022] ++ tail) = some tail from by
      intro tail
      rfl) suffix270
  | decide +kernel

theorem ok_root_2_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.l T4_0.l T5_11.l suffix271 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.l T4_0.l T5_11.l ([0, 4021721539795929170, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_2_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.l T4_0.l T5_11.r suffix274 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.l T4_0.l T5_11.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.l T4_0.r T5_11.l suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.l T4_0.r T5_11.r suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.r T4_0.l T5_11.l suffix275 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.r T4_0.l T5_11.l ([0, 4526124448937100658, 3868599581316573186, 4607347099948000858, 3985692940068718706, 4607848631060898318, 4219880377753331162, 4608024038074204982, 4373002404834756146, 4607532375547937238] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_2_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.r T4_0.l T5_11.r suffix285 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.r T4_0.l T5_11.r ([3607390690907957594] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_2_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.r T4_0.r T5_11.l suffix286 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.l T3_2.r T4_0.r T5_11.l ([4607425422753966130] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_2_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.r T4_0.r T5_11.r suffix287 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.l T3_2.r T4_0.r T5_11.r ([3805548834421467562] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

theorem ok_root_2_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.l T4_0.l T5_11.l suffix288 = some suffix299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.l T4_0.l T5_11.l ([0, 3823563388194855378, 17, 3985692734626462346, 17, 3643419635111672610, 17, 3652655266685524842, 3607390940970670938, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix299
  | decide +kernel

theorem ok_root_2_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.l T4_0.l T5_11.r suffix299 = some suffix300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.l T4_0.l T5_11.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix300
  | decide +kernel

theorem ok_root_2_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.l T4_0.r T5_11.l suffix300 = some suffix301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.l T4_0.r T5_11.l ([3841577726683216890] ++ tail) = some tail from by
      intro tail
      rfl) suffix301
  | decide +kernel

theorem ok_root_2_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.l T4_0.r T5_11.r suffix301 = some suffix301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix301
  | decide +kernel

theorem ok_root_2_0_11_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.l suffix302 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.l ([0, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 71, 131, 71, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_2_0_11_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.r suffix334 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.r ([3733491712846448938] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_2_0_11_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.l suffix335 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.l ([4436052310992918682] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_2_0_11_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.r suffix336 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.r ([3850585097359989138] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_2_0_11_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.l suffix337 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.l ([0, 131, 131, 131, 131, 131, 131, 131, 451, 71, 131, 71, 131, 71, 131, 71, 131, 131, 131, 131, 4553146441787770082, 4608015928660541646, 4607356934329426614, 4608112368225001822, 451, 131, 131, 131, 131, 131, 131, 131, 131] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_2_0_11_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.r suffix370 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.r ([0, 131, 451, 451, 451, 451, 451, 451, 451, 131, 17, 131, 451, 131, 451, 131, 451, 17, 17, 17, 17, 4300945372942992586, 451, 451, 131, 17, 131, 17, 4129808647240623618, 17, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_2_0_11_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.l suffix402 = some suffix431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.l ([0, 131, 451, 451, 451, 451, 451, 451, 451, 131, 131, 4545087598402041386, 451, 131, 131, 451, 451, 4607883558618858422, 4607259748676666682, 21, 451, 131, 131, 4607839355259368858, 4607189217134130938, 4608050555503854374, 451, 4608208541890986926, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix431
  | decide +kernel

theorem ok_root_2_0_11_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.r suffix431 = some suffix456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.r ([0, 451, 451, 451, 451, 451, 451, 451, 131, 451, 451, 451, 451, 451, 451, 451, 451, 451, 4102786676551649210, 17, 4183851289732265994, 451, 451, 451, 451] ++ tail) = some tail from by
      intro tail
      rfl) suffix456
  | decide +kernel

theorem ok_root_2_0_11_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.l suffix456 = some suffix489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.l ([0, 71, 71, 71, 131, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 131, 131, 131, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix489
  | decide +kernel

theorem ok_root_2_0_11_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.r suffix489 = some suffix490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.r ([3589376658014853706] ++ tail) = some tail from by
      intro tail
      rfl) suffix490
  | decide +kernel

theorem ok_root_2_0_11_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.l suffix490 = some suffix491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.l ([3994805461361629866] ++ tail) = some tail from by
      intro tail
      rfl) suffix491
  | decide +kernel

theorem ok_root_2_0_11_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.r suffix491 = some suffix492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.r ([3724484462504295090] ++ tail) = some tail from by
      intro tail
      rfl) suffix492
  | decide +kernel

theorem ok_root_2_0_11_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.l suffix492 = some suffix525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.l ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix525
  | decide +kernel

theorem ok_root_2_0_11_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.r suffix525 = some suffix558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.r ([0, 71, 131, 71, 131, 71, 3679448984815511698, 71, 451, 71, 131, 71, 71, 71, 71, 71, 71, 131, 17, 131, 17, 131, 3787535230053230578, 71, 3850585470485825554, 71, 17, 71, 131, 71, 3652427301386635474, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix558
  | decide +kernel

theorem ok_root_2_0_11_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.l suffix558 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.l ([0, 71, 71, 71, 131, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 4607593210884405058, 4382009373187487858, 71, 71, 71, 4607294701497448098, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_2_0_11_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.r suffix591 = some suffix624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.l T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.r ([0, 131, 451, 451, 451, 71, 451, 451, 451, 71, 131, 71, 3688455708434963154, 71, 71, 71, 451, 131, 17, 4039736187563923722, 17, 131, 451, 451, 451, 71, 3697462993362950610, 71, 3751506077431740954, 71, 71, 71, 3850585243380422994] ++ tail) = some tail from by
      intro tail
      rfl) suffix624
  | decide +kernel

theorem ok_root_2_0_11_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.l suffix624 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.l ([4084772200791713514] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_2_0_11_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.r suffix625 = some suffix626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_0.l.l T5_11.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix626
  | decide +kernel

theorem ok_root_2_0_11_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.l suffix626 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.l ([4237894330772019074] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_2_0_11_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.r suffix627 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.l T4_0.l.r T5_11.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_2_0_11_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.l suffix628 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.l ([4607189620077978534] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_2_0_11_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.r suffix629 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_0.l.l T5_11.l.r ([3976686118410847922] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_2_0_11_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.l suffix630 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.l ([4607417846473393258] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_2_0_11_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.r suffix631 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.l T3_2.r.r T4_0.l.r T5_11.l.r ([4084772286473070346] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_2_0_11_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.l suffix632 = some suffix633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.l ([3868599616279525530] ++ tail) = some tail from by
      intro tail
      rfl) suffix633
  | decide +kernel

theorem ok_root_2_0_11_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.r suffix633 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_0.l.l T5_11.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_2_0_11_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.l suffix634 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.l ([4003707399264762162] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_2_0_11_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.r suffix635 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.l T4_0.l.r T5_11.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_2_0_11_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.l suffix636 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.l ([4201865911303693922] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_2_0_11_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.r suffix637 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_0.l.l T5_11.l.r ([3805549439994923026] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_2_0_11_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.l suffix638 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.l ([4436052723075184346] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_2_0_11_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.r suffix639 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_3.l.r T2_7.r.r T3_2.r.r T4_0.l.r T5_11.l.r ([3913635638121883754] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_2_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.r T4_0.l T5_11.l suffix301 = some suffix640 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_7.r T3_2.r T4_0.l T5_11.l suffix302 = some suffix640
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix624)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix456)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix337)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix334)
            · exact ok_root_2_0_11_b12_b0
            · exact ok_root_2_0_11_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_2_0_11_b12_b2
            · exact ok_root_2_0_11_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix370)
            · exact ok_root_2_0_11_b12_b4
            · exact ok_root_2_0_11_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix431)
            · exact ok_root_2_0_11_b12_b6
            · exact ok_root_2_0_11_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix492)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix489)
            · exact ok_root_2_0_11_b12_b8
            · exact ok_root_2_0_11_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix491)
            · exact ok_root_2_0_11_b12_b10
            · exact ok_root_2_0_11_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix525)
            · exact ok_root_2_0_11_b12_b12
            · exact ok_root_2_0_11_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_0_11_b12_b14
            · exact ok_root_2_0_11_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
            · exact ok_root_2_0_11_b12_b16
            · exact ok_root_2_0_11_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_2_0_11_b12_b18
            · exact ok_root_2_0_11_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
            · exact ok_root_2_0_11_b12_b20
            · exact ok_root_2_0_11_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
            · exact ok_root_2_0_11_b12_b22
            · exact ok_root_2_0_11_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix633)
            · exact ok_root_2_0_11_b12_b24
            · exact ok_root_2_0_11_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
            · exact ok_root_2_0_11_b12_b26
            · exact ok_root_2_0_11_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix637)
            · exact ok_root_2_0_11_b12_b28
            · exact ok_root_2_0_11_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
            · exact ok_root_2_0_11_b12_b30
            · exact ok_root_2_0_11_b12_b31

theorem ok_root_2_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.r T4_0.l T5_11.r suffix640 = some suffix655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.r T4_0.l T5_11.r ([0, 17, 17, 3724484732090214586, 3823563722422855906, 17, 17, 3589376837841963442, 17, 3706470230979029466, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix655
  | decide +kernel

theorem ok_root_2_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.r T4_0.r T5_11.l suffix655 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_7.r T3_2.r T4_0.r T5_11.l ([0, 4608041270152975930, 4391016571985532994, 3806199213922982594, 3868599453350951762, 4472722501775923442, 4156829623369652738, 4166153035615050362, 4607329774426503050, 4048743412529813730] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_2_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.r T4_0.r T5_11.r suffix665 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_7.r T3_2.r T4_0.r T5_11.r ([3868599581567375978] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.l T4_0.l T5_11.l suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.l T4_0.l T5_11.r suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.l T4_0.r T5_11.l suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.l T4_0.r T5_11.r suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.r T4_0.l T5_11.l suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.r T4_0.l T5_11.r suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.r T4_0.r T5_11.l suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.l T3_2.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.r T4_0.r T5_11.r suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.l T3_2.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_0_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.l T4_0.l T5_11.l suffix666 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.l T4_0.l T5_11.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_2_0_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.l T4_0.l T5_11.r suffix667 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_2_0_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.l T4_0.r T5_11.l suffix667 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_2_0_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.l T4_0.r T5_11.r suffix667 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_2_0_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.r T4_0.l T5_11.l suffix667 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.r T4_0.l T5_11.l ([3787534882949179178] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_2_0_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.r T4_0.l T5_11.r suffix668 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.r T4_0.l T5_11.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_2_0_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.r T4_0.r T5_11.l suffix669 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_3.r T2_7.r T3_2.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_2_0_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.r T4_0.r T5_11.r suffix669 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_3.r T2_7.r T3_2.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_2_0_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_7.v).add T3_2.v).add T4_0.v).add T5_11.v) T1_3 T2_7 T3_2 T4_0 T5_11 suffix270 = some suffix669 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_7 T3_2 T4_0 T5_11 suffix271 = some suffix669
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix288)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix274)
            · exact ok_root_2_0_11_b0
            · exact ok_root_2_0_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix275)
            · exact ok_root_2_0_11_b2
            · exact ok_root_2_0_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
            · exact ok_root_2_0_11_b4
            · exact ok_root_2_0_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix287)
            · exact ok_root_2_0_11_b6
            · exact ok_root_2_0_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix299)
            · exact ok_root_2_0_11_b8
            · exact ok_root_2_0_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix301)
            · exact ok_root_2_0_11_b10
            · exact ok_root_2_0_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_2_0_11_b12
            · exact ok_root_2_0_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
            · exact ok_root_2_0_11_b14
            · exact ok_root_2_0_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_0_11_b16
            · exact ok_root_2_0_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_0_11_b18
            · exact ok_root_2_0_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_0_11_b20
            · exact ok_root_2_0_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_2_0_11_b22
            · exact ok_root_2_0_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_2_0_11_b24
            · exact ok_root_2_0_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_2_0_11_b26
            · exact ok_root_2_0_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
            · exact ok_root_2_0_11_b28
            · exact ok_root_2_0_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_2_0_11_b30
            · exact ok_root_2_0_11_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_07
