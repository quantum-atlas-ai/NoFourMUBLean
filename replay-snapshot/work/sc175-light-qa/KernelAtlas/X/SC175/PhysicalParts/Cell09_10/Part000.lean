import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell09_10
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_10.v).add v.v) T1_9 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7539280796121642, 3263332926201240702, 13, 3636762259366018214, 3726957397232896618, 3582859801444174034, 4429686065284274658, 0, 4178623579306132454, 0, 3265106596062111242, 17, 2363752094070458402, 13, 2354430902639008138, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix16 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([801338824121644394, 7865831437375170, 0, 0, 7012773974723106, 6722039422249410, 456236182371314942, 0, 0, 0, 0, 0, 0, 0, 4123406106469742538, 4240781171925194842, 4096789128892298930, 4159848320136976250, 4033967432636925170, 13, 3853295681868331122, 3799340447127955234, 13, 3763329242504382418, 3736457178179454442, 4322782748199412222, 0, 0, 5, 4007293280462231506, 5, 3953426006945347162, 5, 3907673129140533602, 3664619486432876546, 3844693103227353314, 3637721034105272010, 3264542673108736162, 0, 3611152434784265190, 17, 2850381228546048006, 2103177622005252822, 1283336784673949426, 0, 0, 17, 17, 8704565200615554, 1174567725297572506, 1291836803770227410] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add v.v) T1_9 T2_10 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix67 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([2965078548800211762, 0, 0, 8147459768860646, 467005179049689086, 8109298204274134, 1723553870983995342, 7137159121267714, 520337045287018494, 0, 2109773007240044534] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

noncomputable def run_root_2_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_2.v).add T4_1.v).add v.v) T1_9 T2_10 T3_2 T4_1 v

theorem ok_root_2_1_0 : run_root_2_1 T5_0 suffix78 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_2_1_1 : run_root_2_1 T5_1 suffix78 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_2_1_2 : run_root_2_1 T5_2 suffix78 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_2_1_3 : run_root_2_1 T5_3 suffix78 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_2_1_4 : run_root_2_1 T5_4 suffix78 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_2_1_5 : run_root_2_1 T5_5 suffix78 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_2_1_6 : run_root_2_1 T5_6 suffix78 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_6 ([8820627833893142] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_2_1_7 : run_root_2_1 T5_7 suffix79 = some suffix92 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_1 T5_7 ([0, 7356156157356082, 7285590130276010, 0, 21, 7286302038046562, 7524041019004506, 21, 7950380272269466, 7813724768916150, 7619420498352050, 8257668434376778, 8257342688384346] ++ tail) = some tail from by
      intro tail
      rfl) suffix92
  | decide +kernel

theorem ok_root_2_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.l T4_1.l T5_8.l suffix93 = some suffix190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.l T4_1.l T5_8.l ([0, 21, 21, 0, 21, 347, 347, 347, 21, 347, 21, 21, 21, 0, 21, 347, 21, 855083724706967198, 347, 347, 21, 21, 21, 21, 347, 21, 882140438123884110, 21, 21, 0, 21, 347, 21, 347, 21, 347, 21, 347, 21, 21, 21, 699, 699, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 21, 347, 347, 347, 347, 347, 347, 347, 21, 21, 347, 21, 347, 347, 347, 21, 21, 21, 0, 21, 347, 21, 347, 347, 347, 21, 347, 21, 21, 21, 347, 21, 21, 8424664592772662, 21, 8036444168019582, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix190
  | decide +kernel

theorem ok_root_2_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.l T4_1.l T5_8.r suffix190 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.l.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.l T4_1.l T5_8.r ([0, 791359863511134206, 520386705935200254, 0, 347, 1715508069507821566, 347, 347, 377728655563960286, 882087730285031182, 347, 347, 1670559956787982262, 918151634366779046, 1751545559557419006, 2777332357424840702, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 6362369435700438, 7356635825409822, 1614894570872266750, 0, 347, 439974294548434942, 347, 347, 347, 347, 347, 347, 21, 6143209686936314, 21, 7242505412660510, 347, 347, 347, 347, 347, 347, 347, 347, 21, 8003044606733894, 347, 347, 0, 347, 347, 347, 1160163121215926270, 347, 347, 347, 0, 1553615320547676158, 1670630213863133038, 347, 347, 179710768930246502, 909188355447696998, 347, 347, 699, 699, 2696701858299076606, 7575902538403342, 1372086428663009278] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_2_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.l T4_1.r T5_8.l suffix298 = some suffix450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.l T4_1.r T5_8.l ([0, 21, 6272756222905406, 6045479120647578, 374693423644104194, 0, 21, 347, 21, 21, 21, 347, 21, 347, 21, 21, 21, 347, 21, 347, 21, 21, 21, 21, 699, 21, 699, 21, 699, 21, 699, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 21, 347, 347, 347, 347, 347, 15088060366582646, 0, 347, 347, 347, 347, 1747738212693340310, 347, 193988450817405566, 347, 347, 347, 347, 374492315718251174, 347, 347, 347, 1342537288453378254, 347, 21, 347, 347, 347, 464283327101137382, 347, 21, 21, 0, 347, 347, 21, 347, 347, 347, 347, 347, 21, 21, 347, 21, 347, 347, 21, 347, 347, 347, 347, 347, 347, 21, 347, 21, 5364426139661834, 21, 7100133283150394, 6387152627488786, 7241651943970898, 0, 699, 699, 699, 699, 699, 347, 699, 347, 699, 699, 699, 699, 699, 347, 699, 347, 699, 699, 699, 699, 699, 699, 699, 699, 6801633299944970, 47142926303623542, 21, 6872525224114586, 21, 6291872120551394] ++ tail) = some tail from by
      intro tail
      rfl) suffix450
  | decide +kernel

theorem ok_root_2_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.l T4_1.r T5_8.r suffix450 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.l.v).add T4_1.r.v).add T5_8.r.v) T1_9.l T2_10.l T3_2.l T4_1.r T5_8.r ([0, 1181184038680234922, 3054759969754877086, 1964419265531119610, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 1793655613332717566, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 3450729660799412402, 5284728843078458, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 495568797084044126, 2395921053334546730, 835813562531876174, 0, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 699, 699, 699, 347, 699, 347, 347, 347, 1645868098279628798, 0, 2739622714559358546, 347, 347, 347, 347, 572544107201435042, 347, 347, 347, 347, 699, 699, 699, 699, 347, 699, 699, 3046447661136628202, 0, 21, 347, 347, 347, 347, 347, 347, 347, 347, 699, 699, 699, 347, 0, 347, 347, 347, 347, 5600555019418010, 1865110610806107198] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_2_1_8_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.l suffix626 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.l ([7717327016323730] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_2_1_8_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.r suffix627 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.r ([0, 323421963792452982, 95, 95, 95, 95, 95, 95, 95, 21, 305390016046558630, 21, 347, 7888867230084206, 95, 95, 95, 404521872737750350, 95, 95, 95, 95, 21, 386481111718972782, 737752931941854598, 7994377279245470, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_2_1_8_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.l suffix654 = some suffix686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.l ([0, 21, 347, 1523, 347, 1523, 95, 1523, 347, 21, 21, 21, 347, 21, 7119489241143586, 21, 347, 1523, 1523, 1523, 699, 1523, 1523, 1523, 699, 21, 21, 699, 21, 21, 21, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix686
  | decide +kernel

theorem ok_root_2_1_8_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.r suffix686 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.r ([0, 95, 95, 347, 95, 95, 95, 95, 95, 347, 347, 347, 347, 95, 95, 95, 95, 347, 95, 347, 95, 95, 95, 95, 95, 347, 347, 347, 347, 95, 95, 347, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_2_1_8_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.l suffix719 = some suffix720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.l ([8038680152001202] ++ tail) = some tail from by
      intro tail
      rfl) suffix720
  | decide +kernel

theorem ok_root_2_1_8_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.r suffix720 = some suffix745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix745
  | decide +kernel

theorem ok_root_2_1_8_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.l suffix745 = some suffix771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.l ([0, 7233812575828226, 95, 1523, 95, 95, 6908589486143146, 95, 21, 7145911808669978, 6758978712688490, 6794214548862850, 95, 6811875395712826, 1523, 95, 1523, 95, 95, 7392124860692754, 95, 7497591876074138, 7084279132887274, 7198628195334458, 7567977665919682, 7260243678746938] ++ tail) = some tail from by
      intro tail
      rfl) suffix771
  | decide +kernel

theorem ok_root_2_1_8_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.r suffix771 = some suffix804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix804
  | decide +kernel

theorem ok_root_2_1_8_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.l suffix804 = some suffix805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix805
  | decide +kernel

theorem ok_root_2_1_8_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.r suffix805 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.r ([7392090659531714] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_2_1_8_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.l suffix806 = some suffix807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.l ([6987419550275746] ++ tail) = some tail from by
      intro tail
      rfl) suffix807
  | decide +kernel

theorem ok_root_2_1_8_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.r suffix807 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.r ([0, 347, 347, 347, 347, 7084364981778754, 347, 347, 347, 21, 21, 21, 347, 21, 7066832900053362, 21, 347, 21, 347, 347, 347, 21, 347, 347, 347, 21, 21, 347, 21, 21, 21, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_2_1_8_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.l suffix839 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.l ([7418564787997202] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_2_1_8_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.r suffix840 = some suffix841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.r ([7585870473874454] ++ tail) = some tail from by
      intro tail
      rfl) suffix841
  | decide +kernel

theorem ok_root_2_1_8_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.l suffix841 = some suffix842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.l ([7119549639063594] ++ tail) = some tail from by
      intro tail
      rfl) suffix842
  | decide +kernel

theorem ok_root_2_1_8_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.r suffix842 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.r ([0, 7101982883133746, 95, 347, 95, 95, 95, 95, 95, 21, 7066858615372130, 6697534851749826, 347, 6996489976166602, 1139, 6697560588040090, 1139, 7453654385785482, 95, 7145911766710610, 95, 95, 95, 95, 95, 21, 7444901225626274, 21, 347, 7295402171873786, 1139, 7040427449661682, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_2_1_8_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.l suffix875 = some suffix876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.l ([8161279993523206] ++ tail) = some tail from by
      intro tail
      rfl) suffix876
  | decide +kernel

theorem ok_root_2_1_8_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.r suffix876 = some suffix877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.l.r ([521870326408424942] ++ tail) = some tail from by
      intro tail
      rfl) suffix877
  | decide +kernel

theorem ok_root_2_1_8_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.l suffix877 = some suffix878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.l ([7866491264383498] ++ tail) = some tail from by
      intro tail
      rfl) suffix878
  | decide +kernel

theorem ok_root_2_1_8_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.r suffix878 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.l.r ([0, 699, 699, 699, 347, 95, 95, 699, 95, 699, 699, 699, 347, 699, 95, 699, 95, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699, 699] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_2_1_8_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.l suffix909 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.l ([494602858946776034] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_2_1_8_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.r suffix910 = some suffix911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.l.r ([1143182434341276926] ++ tail) = some tail from by
      intro tail
      rfl) suffix911
  | decide +kernel

theorem ok_root_2_1_8_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.l suffix911 = some suffix912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.l ([8302154828896770] ++ tail) = some tail from by
      intro tail
      rfl) suffix912
  | decide +kernel

theorem ok_root_2_1_8_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.r suffix912 = some suffix945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.l.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 1523, 95, 699, 95, 95, 95, 95, 95, 566519586647280830, 95, 699, 95, 728631520916958398, 95, 699, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix945
  | decide +kernel

theorem ok_root_2_1_8_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.l suffix945 = some suffix945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix945
  | decide +kernel

theorem ok_root_2_1_8_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.r suffix945 = some suffix946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.l.r ([7906382307798230] ++ tail) = some tail from by
      intro tail
      rfl) suffix946
  | decide +kernel

theorem ok_root_2_1_8_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.l suffix946 = some suffix947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix947
  | decide +kernel

theorem ok_root_2_1_8_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.r suffix947 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.r T5_8.l.r ([7541276340513594] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_2_1_8_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.l suffix948 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_2_1_8_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.r suffix948 = some suffix949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.l T5_8.l.r ([332244771511250150] ++ tail) = some tail from by
      intro tail
      rfl) suffix949
  | decide +kernel

theorem ok_root_2_1_8_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.l suffix949 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.l ([7567896422234570] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_2_1_8_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.r suffix950 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_9.l.r T2_10.l.r T3_2.r.r T4_1.l.r T5_8.l.r ([7814186548497282] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_2.r.v).add T4_1.l.v).add T5_8.l.v) T1_9.l T2_10.l T3_2.r T4_1.l T5_8.l suffix625 = some suffix951 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_2.r T4_1.l T5_8.l suffix626 = some suffix951
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix875)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix804)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_2_1_8_b4_b0
            · exact ok_root_2_1_8_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix686)
            · exact ok_root_2_1_8_b4_b2
            · exact ok_root_2_1_8_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix745)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix720)
            · exact ok_root_2_1_8_b4_b4
            · exact ok_root_2_1_8_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix771)
            · exact ok_root_2_1_8_b4_b6
            · exact ok_root_2_1_8_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
            · exact ok_root_2_1_8_b4_b8
            · exact ok_root_2_1_8_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix807)
            · exact ok_root_2_1_8_b4_b10
            · exact ok_root_2_1_8_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_2_1_8_b4_b12
            · exact ok_root_2_1_8_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix842)
            · exact ok_root_2_1_8_b4_b14
            · exact ok_root_2_1_8_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix945)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix876)
            · exact ok_root_2_1_8_b4_b16
            · exact ok_root_2_1_8_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix878)
            · exact ok_root_2_1_8_b4_b18
            · exact ok_root_2_1_8_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
            · exact ok_root_2_1_8_b4_b20
            · exact ok_root_2_1_8_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix912)
            · exact ok_root_2_1_8_b4_b22
            · exact ok_root_2_1_8_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix945)
            · exact ok_root_2_1_8_b4_b24
            · exact ok_root_2_1_8_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix947)
            · exact ok_root_2_1_8_b4_b26
            · exact ok_root_2_1_8_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix948)
            · exact ok_root_2_1_8_b4_b28
            · exact ok_root_2_1_8_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
            · exact ok_root_2_1_8_b4_b30
            · exact ok_root_2_1_8_b4_b31

theorem ok_root_2_1_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.l suffix952 = some suffix980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.l ([0, 95, 2814253866445979646, 95, 95, 95, 95, 95, 95, 999137348721438446, 1949501762013581310, 347, 347, 95, 95, 95, 95, 95, 95, 95, 95, 95, 1035201252803194494, 1823594400393228286, 95, 1859517781709787022, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix980
  | decide +kernel

theorem ok_root_2_1_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.r suffix980 = some suffix981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.r ([2993540701582532398] ++ tail) = some tail from by
      intro tail
      rfl) suffix981
  | decide +kernel

theorem ok_root_2_1_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.l suffix981 = some suffix1014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 347, 347, 347, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 347, 347, 347, 347, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix1014
  | decide +kernel

theorem ok_root_2_1_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.r suffix1014 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.r ([0, 347, 347, 347, 347, 95, 95, 95, 95, 347, 347, 347, 347, 95, 347, 95, 347, 347, 347, 347, 95, 95, 95, 95, 347, 3845207938662670150, 347, 347, 95, 347, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_2_1_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.l suffix1046 = some suffix1076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix1076
  | decide +kernel

theorem ok_root_2_1_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.r suffix1076 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.r ([3146619469049110054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_2_1_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.l suffix1077 = some suffix1110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix1110
  | decide +kernel

theorem ok_root_2_1_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.r suffix1110 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_2_1_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.l suffix1143 = some suffix1167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.l ([0, 323378043456744950, 1053154138790768526, 7985589826145726, 881947095917572094, 422413263383686614, 1161187796239159142, 71036018893565366, 990007167372890054, 7576773800545242, 7950439746490046, 7875741784739022, 476421283129839190, 7576816674753490, 134007283199094374, 422501112644840878, 1080219631120936686, 719729745929260454, 530552319329611150, 1165744077935578822, 21, 494541088726797830, 16992823365381350, 575561918734216670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1167
  | decide +kernel

theorem ok_root_2_1_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.r suffix1167 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.r ([1912273089531019262] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_2_1_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.r.l suffix1168 = some suffix1201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.r.l ([0, 347, 347, 347, 347, 95, 95, 95, 95, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 95, 95, 95, 95, 7629494482226122, 71088649422769718, 347, 347, 7664708818447322, 347, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix1201
  | decide +kernel

theorem ok_root_2_1_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.r.r suffix1201 = some suffix1232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.l T4_1.l.r T5_8.r.r ([0, 347, 3736273266390605438, 347, 347, 347, 347, 347, 347, 1208471162331602942, 3028997581016604670, 347, 347, 347, 3137128055491878910, 347, 347, 347, 347, 347, 347, 3291265708041961470, 95, 347, 1062020514791993342, 347, 347, 1098084573358223358, 2417418529332330494, 347, 347] ++ tail) = some tail from by
      intro tail
      rfl) suffix1232
  | decide +kernel

theorem ok_root_2_1_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.r.l suffix1232 = some suffix1233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.r.l ([323049483518914558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1233
  | decide +kernel

theorem ok_root_2_1_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.r.r suffix1233 = some suffix1234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.l T5_8.r.r ([2245636476304154622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1234
  | decide +kernel

theorem ok_root_2_1_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.r.l suffix1234 = some suffix1267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 7172437283170914, 347, 347, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 7691131356613602, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix1267
  | decide +kernel

theorem ok_root_2_1_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.r.r suffix1267 = some suffix1300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.l T2_10.l.r T3_2.r.r T4_1.l.r T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 1321132483437756414, 1920005079650836478, 347, 347, 95, 1139, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 1201614665539022734, 2471479411435388926, 95, 347, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix1300
  | decide +kernel

theorem ok_root_2_1_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.l suffix1300 = some suffix1301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.l ([1481321103565901806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1301
  | decide +kernel

theorem ok_root_2_1_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.r suffix1301 = some suffix1302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.l T5_8.r.r ([2633951693519798270] ++ tail) = some tail from by
      intro tail
      rfl) suffix1302
  | decide +kernel

theorem ok_root_2_1_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.l suffix1302 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.l ([0, 347, 347, 347, 347, 95, 95, 95, 95, 347, 347, 347, 347, 95, 95, 95, 95, 1778576047820377750, 699, 699, 95, 95, 95, 95, 1210885507066670566, 699, 347, 699, 1841564904312090286, 347, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_2_1_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.r suffix1333 = some suffix1349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.l T4_1.l.r T5_8.r.r ([0, 347, 95, 95, 95, 2688355163504975870, 347, 347, 95, 3462868308603453438, 95, 347, 95, 2706536481548042238, 347, 3454045621026447358] ++ tail) = some tail from by
      intro tail
      rfl) suffix1349
  | decide +kernel

theorem ok_root_2_1_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.l suffix1349 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.l ([1904431044997951150] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_2_1_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.r suffix1350 = some suffix1351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.l T5_8.r.r ([2841170370453938174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1351
  | decide +kernel

theorem ok_root_2_1_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.l suffix1351 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.l ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

theorem ok_root_2_1_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.r suffix1384 = some suffix1414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_1.l.r.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.l T3_2.r.r T4_1.l.r T5_8.r.r ([0, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95, 95] ++ tail) = some tail from by
      intro tail
      rfl) suffix1414
  | decide +kernel

theorem ok_root_2_1_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.l suffix1414 = some suffix1415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.l.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.l ([512564274739040046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1415
  | decide +kernel

theorem ok_root_2_1_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.r suffix1415 = some suffix1416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_1.l.l.v).add T5_8.r.r.v) T1_9.l.r T2_10.l.r T3_2.r.l T4_1.l.l T5_8.r.r ([1687862370364477438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1416
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
