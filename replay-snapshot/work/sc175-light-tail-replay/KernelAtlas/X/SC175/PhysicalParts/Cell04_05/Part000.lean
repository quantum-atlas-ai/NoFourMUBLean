import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell04_05
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_5.v).add v.v) T1_4 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 629210928385572214, 655467265797332742, 7345036043525686, 835294592381779486, 1327365627499945054, 1389985013448629542, 782333315540163822, 1497833910731742286, 0, 8061823319604518, 7504061787274278, 827769534339456070, 494881394232519642, 13, 8114462371994758, 8150256964491978, 1034288604772473878, 557342451144113066, 0, 0, 0, 2542985684941318738, 2957149725294213530, 1759685458792831698, 2227761624511420690, 0, 7575570637490466, 3434437823534944262, 2992793944472293382, 2902589888496359306, 0, 0, 0, 961985233735909038, 0, 197512536721981022, 8115513741261966, 485416796677930670, 8132423254154638, 62079655217200518, 7838892211764122, 241805212317122150, 7688873542458510, 566842229972942230, 881707467254267294, 80365904369548526, 0, 7939953236474698, 8009862545054706, 21, 7671689822485274, 8519314100903110, 8484559686470490, 8115432707250938, 8063038828648866, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_5.v).add T3_1.v).add v.v) T1_4 T2_5 T3_1 v L5

noncomputable def run_root_1_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_1.v).add T4_0.v).add v.v) T1_4 T2_5 T3_1 T4_0 v

theorem ok_root_1_0_0 : run_root_1_0 T5_0 suffix58 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

theorem ok_root_1_0_1 : run_root_1_0 T5_1 suffix58 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_0_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_5.l T3_1.l T4_0.l T5_2.l suffix60 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_5.l T3_1.l T4_0.l T5_2.l ([1281837049199689510] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_1_0_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_5.l T3_1.l T4_0.l T5_2.r suffix61 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_5.l T3_1.l T4_0.l T5_2.r ([0, 449084535527398590, 539336847469903438] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_1_0_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_5.l T3_1.l T4_0.r T5_2.l suffix64 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_5.l T3_1.l T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_1_0_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_5.l T3_1.l T4_0.r T5_2.r suffix64 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_5.l T3_1.l T4_0.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_1_0_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_5.l T3_1.r T4_0.l T5_2.l suffix64 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_5.l T3_1.r T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_1_0_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_5.l T3_1.r T4_0.l T5_2.r suffix64 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_5.l T3_1.r T4_0.l T5_2.r ([1840539996627374078] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_1_0_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_5.l T3_1.r T4_0.r T5_2.l suffix65 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_5.l T3_1.r T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_1_0_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_5.l T3_1.r T4_0.r T5_2.r suffix65 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_5.l T3_1.r T4_0.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_1_0_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_5.r T3_1.l T4_0.l T5_2.l suffix65 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_5.r T3_1.l T4_0.l T5_2.l ([0, 303940445312908814, 474681535539183470, 754977466274889022, 520570512250764638, 763113852932750894, 736549934441954974, 942686160566353918] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_1_0_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_5.r T3_1.l T4_0.l T5_2.r suffix73 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_5.r T3_1.l T4_0.l T5_2.r ([0, 97223222704995822, 7239474681298206, 1, 7089975266606774, 6887673885097390, 7011137123785886, 114182090731224918, 6324673029357166, 78584705183645518, 6747340106563062, 1, 320851227127955454, 457871832381275422, 88717400584715518, 790566459212914046, 493425640963972478, 547979008738746038, 106819759529426598, 943363390925397838, 628208174250729350, 259502557385194742, 7415465068420214, 466017015132143134, 96853787242552846, 0, 304485760222886898, 223482599736081330, 1, 250442616091442294, 891, 891, 891, 891, 891, 891, 891, 891, 891, 376912901585238762, 394355245255179398, 739, 548084862821596074, 458074494515280730, 502221733885762990, 358194506773724558, 891, 891, 891, 891, 891, 891, 891, 891, 0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 791, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 672610963513065470, 0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

theorem ok_root_1_0_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_5.r T3_1.l T4_0.r T5_2.l suffix181 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_5.r T3_1.l T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

theorem ok_root_1_0_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_5.r T3_1.l T4_0.r T5_2.r suffix181 = some suffix184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_5.r T3_1.l T4_0.r T5_2.r ([0, 483521240782970550, 942127936032522238] ++ tail) = some tail from by
      intro tail
      rfl) suffix184
  | decide +kernel

theorem ok_root_1_0_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_5.r T3_1.r T4_0.l T5_2.l suffix184 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.l T2_5.r T3_1.r T4_0.l T5_2.l ([1928888083734183934] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_1_0_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_5.r T3_1.r T4_0.l T5_2.r suffix185 = some suffix238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.l T2_5.r T3_1.r T4_0.l T5_2.r ([0, 1, 1140801787200036862, 1258033176993546238, 1, 3333296181232017278, 1516060272642494462, 1282057999219281918, 1, 3582783841980546734, 1380354497556152318, 0, 791, 791, 739, 791, 791, 791, 791, 739, 791, 791, 791, 791, 791, 739, 1960849165049114622, 739, 2417168578712267706, 791, 1, 791, 791, 739, 791, 739, 791, 791, 791, 791, 1892379557896818686, 0, 739, 739, 1351569006777487358, 739, 1, 739, 1, 791, 3473923334609071742, 3816232722339208654, 3661935547330338174] ++ tail) = some tail from by
      intro tail
      rfl) suffix238
  | decide +kernel

theorem ok_root_1_0_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_5.r T3_1.r T4_0.r T5_2.l suffix238 = some suffix238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.l T2_5.r T3_1.r T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix238
  | decide +kernel

theorem ok_root_1_0_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_5.r T3_1.r T4_0.r T5_2.r suffix238 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.l T2_5.r T3_1.r T4_0.r T5_2.r ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

theorem ok_root_1_0_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_5.l T3_1.l T4_0.l T5_2.l suffix240 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_5.l T3_1.l T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

theorem ok_root_1_0_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_5.l T3_1.l T4_0.l T5_2.r suffix240 = some suffix241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_5.l T3_1.l T4_0.l T5_2.r ([1408786661641469486] ++ tail) = some tail from by
      intro tail
      rfl) suffix241
  | decide +kernel

theorem ok_root_1_0_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_5.l T3_1.l T4_0.r T5_2.l suffix241 = some suffix241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_5.l T3_1.l T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix241
  | decide +kernel

theorem ok_root_1_0_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_5.l T3_1.l T4_0.r T5_2.r suffix241 = some suffix242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_5.l T3_1.l T4_0.r T5_2.r ([1993511344299330782] ++ tail) = some tail from by
      intro tail
      rfl) suffix242
  | decide +kernel

theorem ok_root_1_0_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_5.l T3_1.r T4_0.l T5_2.l suffix242 = some suffix242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_5.l T3_1.r T4_0.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix242
  | decide +kernel

theorem ok_root_1_0_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_5.l T3_1.r T4_0.l T5_2.r suffix242 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_5.l T3_1.r T4_0.l T5_2.r ([2399368919977659846] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_1_0_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_5.l T3_1.r T4_0.r T5_2.l suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_5.l T3_1.r T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_1_0_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_5.l T3_1.r T4_0.r T5_2.r suffix243 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_5.l T3_1.r T4_0.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_1_0_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_5.r T3_1.l T4_0.l T5_2.l suffix243 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_5.r T3_1.l T4_0.l T5_2.l ([0, 1061591676507380846, 800277387970346102, 1051854402135727358, 1088560754660998494, 1209216505917185702, 1134023104100563794, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_1_0_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_5.r T3_1.l T4_0.l T5_2.r suffix251 = some suffix492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_5.r T3_1.l T4_0.l T5_2.r ([0, 800506043531320382, 485372817030642694, 1070185459977034902, 827087837248142462, 971946293720890766, 602844638532713806, 1254780267738340878, 0, 739, 739, 739, 739, 739, 739, 739, 827272555025513534, 739, 739, 754590439020559422, 739, 809143807315237966, 739, 1, 739, 566213438691343362, 296085525243100050, 799793560575270110, 493671931359059126, 0, 629417954156477002, 557386799987554834, 520860671936560042, 448855914611473258, 9, 701765990601456146, 619957438434507910, 520957471632653366, 891, 891, 891, 891, 891, 891, 891, 891, 9, 755888316775135514, 719423761358518938, 647405809902287450, 9, 818806546715638418, 891, 891, 891, 891, 891, 891, 891, 891, 0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 891436341592586346, 739, 739, 739, 739, 739, 739, 739, 891, 739, 739, 739, 0, 520359277923990654, 636951491302251862, 646169796395302350, 1, 511184952952208574, 385154532155227302, 423, 627900311280533030, 891, 636142251108925318, 423, 423, 781972675994893430, 423, 423, 423, 423, 423, 754731175972322486, 423, 423, 0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 423, 739, 739, 739, 739, 739, 423, 739, 423, 423, 739, 739, 423, 739, 423, 423, 423, 423, 423, 739, 423, 423, 1143127060525095762, 873025432251603722, 13, 1151698853829270410, 1427443217036311606, 1143909963349720002, 1588649171990502606, 1399647521356487838, 926954372884069074, 683839252542257738, 1133517329485462442, 872431696517782378, 1310191614953519906, 0, 900346689649375202, 739, 791925763975674122, 739, 9, 1193450504495912658, 1323, 739, 882288439557355394, 739, 423, 739, 1323, 739, 1323, 739, 9, 1053768289932539562, 1035489691052275674, 954416144708532154, 9, 9, 1427637607809652410, 1134833186220537426, 1044726035188282938, 423, 936357903206446930, 9, 1607782112469529930, 1323, 1382601723221939762, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 0, 423, 423, 423, 423, 423, 739, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix492
  | decide +kernel

theorem ok_root_1_0_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_5.r T3_1.l T4_0.r T5_2.l suffix492 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_5.r T3_1.l T4_0.r T5_2.l ([1992605346659999166] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_1_0_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_5.r T3_1.l T4_0.r T5_2.r suffix493 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_5.r T3_1.l T4_0.r T5_2.r ([0, 13, 1299191742203993766, 1060483369868451158, 817376951038131542, 1235569601458585414, 0, 739, 423, 739, 806729522063925246, 739, 739, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 1262015081553633278, 13, 1597097820168420646, 13, 1133121505810922502, 1542650004386430334, 0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 1533150224559676942] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_1_0_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_5.r T3_1.r T4_0.l T5_2.l suffix553 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.l.v) T1_4.r T2_5.r T3_1.r T4_0.l T5_2.l ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_1_0_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_5.r T3_1.r T4_0.l T5_2.r suffix555 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_2.r.v) T1_4.r T2_5.r T3_1.r T4_0.l T5_2.r ([0, 2093106355562614006, 1949272719772650766, 2164332397710036990, 3389735704955157258, 2942594300517039578, 0, 2060522289818259182, 739, 620335669540962030, 739, 9, 791, 3474767312862494102, 3826013363281083766, 791, 739, 891, 739, 791, 791, 3852604055566744910, 791, 9, 1625796596534195994, 1323, 739, 9, 9, 2601042227507154702, 891, 739, 891, 739, 791, 1323, 791, 0, 1280491660814209022, 2721350223546159102, 1576634613158465534, 3278671392128237566, 1281766680702664598, 1173337328043196414, 1532205271842680830, 4500251580234211310, 0, 2447193527770083326, 739, 1, 739, 3369112820431314942, 2379749914006015998, 739, 739, 1594605142964088830, 739, 2635923062005850110, 739, 2981389802677149222, 739, 1191800241288224710, 739, 1550531854235865086, 739, 4275775071626206910, 4050604033000348838, 3589833492084563606, 1323, 739, 423, 739, 4257312412178324806, 739, 3225850143141879806, 739, 9, 3637117493262981698, 3969090858338229366, 2435749801236007482, 2588748308824649150, 9, 0, 9, 1323, 1323, 9, 1323, 1323, 739, 1323, 9, 1323, 1323, 2570140358720253278, 0, 1323, 739, 423, 739, 9, 3853809017231841386, 4068504005272149046, 423, 739, 423, 423, 1323, 1323, 4203189927636114638, 1323, 9, 2337286181327062826, 423, 423, 9, 4141960288675600530, 423, 423, 423, 423, 1323, 1323, 423, 423, 9, 4258429618375334570] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_1_0_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_5.r T3_1.r T4_0.r T5_2.l suffix682 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.l.v) T1_4.r T2_5.r T3_1.r T4_0.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_1_0_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_5.r T3_1.r T4_0.r T5_2.r suffix682 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_2.r.v) T1_4.r T2_5.r T3_1.r T4_0.r T5_2.r ([0, 2225575316957679614, 0, 1, 739, 1, 739, 423, 423, 423, 2972382577644215886, 3116497954731924982, 1, 3742991364283964782, 2632732709295599614, 2496833175316533246, 0, 423, 3625950198443810438, 423, 423, 423, 423, 423, 423, 423, 423, 4113627859396860958, 423, 423, 423, 423, 423, 423, 423, 2469042118205468670, 4050181760913251446] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_1_0_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_1.v).add T4_0.v).add T5_2.v) T1_4 T2_5 T3_1 T4_0 T5_2 suffix59 = some suffix719 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_5 T3_1 T4_0 T5_2 suffix60 = some suffix719
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix240)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix65)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix61)
            · exact ok_root_1_0_2_b0
            · exact ok_root_1_0_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
            · exact ok_root_1_0_2_b2
            · exact ok_root_1_0_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix65)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
            · exact ok_root_1_0_2_b4
            · exact ok_root_1_0_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix65)
            · exact ok_root_1_0_2_b6
            · exact ok_root_1_0_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix184)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix73)
            · exact ok_root_1_0_2_b8
            · exact ok_root_1_0_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix181)
            · exact ok_root_1_0_2_b10
            · exact ok_root_1_0_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix185)
            · exact ok_root_1_0_2_b12
            · exact ok_root_1_0_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix238)
            · exact ok_root_1_0_2_b14
            · exact ok_root_1_0_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix242)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix240)
            · exact ok_root_1_0_2_b16
            · exact ok_root_1_0_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix241)
            · exact ok_root_1_0_2_b18
            · exact ok_root_1_0_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix242)
            · exact ok_root_1_0_2_b20
            · exact ok_root_1_0_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
            · exact ok_root_1_0_2_b22
            · exact ok_root_1_0_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix553)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix492)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
            · exact ok_root_1_0_2_b24
            · exact ok_root_1_0_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
            · exact ok_root_1_0_2_b26
            · exact ok_root_1_0_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix555)
            · exact ok_root_1_0_2_b28
            · exact ok_root_1_0_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix682)
            · exact ok_root_1_0_2_b30
            · exact ok_root_1_0_2_b31

theorem ok_root_1_0_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_5.l T3_1.l T4_0.l T5_3.l suffix720 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_5.l T3_1.l T4_0.l T5_3.l ([0, 88928506884160694, 98195190454951534, 8158751923264942] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_1_0_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_5.l T3_1.l T4_0.l T5_3.r suffix724 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_5.l T3_1.l T4_0.l T5_3.r ([8608156152073518] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_1_0_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_5.l T3_1.l T4_0.r T5_3.l suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_5.l T3_1.l T4_0.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_1_0_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_5.l T3_1.l T4_0.r T5_3.r suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_5.l T3_1.l T4_0.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_1_0_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_5.l T3_1.r T4_0.l T5_3.l suffix725 = some suffix726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_5.l T3_1.r T4_0.l T5_3.l ([1544019973582897150] ++ tail) = some tail from by
      intro tail
      rfl) suffix726
  | decide +kernel

theorem ok_root_1_0_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_5.l T3_1.r T4_0.l T5_3.r suffix726 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_5.l T3_1.r T4_0.l T5_3.r ([1921953396999330698] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_1_0_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_5.l T3_1.r T4_0.r T5_3.l suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_5.l T3_1.r T4_0.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_1_0_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_5.l T3_1.r T4_0.r T5_3.r suffix727 = some suffix727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_5.l T3_1.r T4_0.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix727
  | decide +kernel

theorem ok_root_1_0_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_5.r T3_1.l T4_0.l T5_3.l suffix727 = some suffix860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_5.r T3_1.l T4_0.l T5_3.l ([0, 21, 7195915130912126, 21, 6914792467356854, 21, 5779745131413406, 7661695602048062, 7644404180958090, 151266418644155774, 7221805579844870, 0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 57625170538201086, 213991358027038686, 6940390933368694, 7442171317443482, 21, 6905240728870190, 6993510946864214, 0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix860
  | decide +kernel

theorem ok_root_1_0_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_5.r T3_1.l T4_0.l T5_3.r suffix860 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_5.r T3_1.l T4_0.l T5_3.r ([0, 21, 21, 6703785752333614] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_1_0_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_5.r T3_1.l T4_0.r T5_3.l suffix864 = some suffix868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_5.r T3_1.l T4_0.r T5_3.l ([0, 132328430958690006, 725999263471742974, 500872230736596990] ++ tail) = some tail from by
      intro tail
      rfl) suffix868
  | decide +kernel

theorem ok_root_1_0_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_5.r T3_1.l T4_0.r T5_3.r suffix868 = some suffix868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_5.r T3_1.l T4_0.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix868
  | decide +kernel

theorem ok_root_1_0_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_5.r T3_1.r T4_0.l T5_3.l suffix868 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.l T2_5.r T3_1.r T4_0.l T5_3.l ([0, 709371214667173886, 659432938145050622, 6511448286596894, 1621557364145811454, 1132131003852169214, 980537040428896254, 692628297687773182, 1902112692841451518, 2001209984087744510, 3344040376485813186, 3199898817939905026, 0, 739, 739, 739, 739, 791, 791, 791, 791, 739, 739, 739, 739, 791, 791, 791, 791, 739, 739, 739, 739, 791, 791, 739, 739, 739, 739, 739, 739, 791, 791, 739, 739, 0, 791, 739, 739, 739, 791, 791, 739, 21, 739, 739, 791, 739, 358875095336439806, 739, 739, 739, 739, 791, 791, 739, 739, 0, 739, 739, 739, 791, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 1425133470254866430, 624087010189225982, 1911090320306614270, 1366506888732610558] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_1_0_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_5.r T3_1.r T4_0.l T5_3.r suffix973 = some suffix979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.l T2_5.r T3_1.r T4_0.l T5_3.r ([0, 1273443967060417822, 97886417694235902, 128737988795441002, 3199687892548982882, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix979
  | decide +kernel

theorem ok_root_1_0_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_5.r T3_1.r T4_0.r T5_3.l suffix979 = some suffix982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.l T2_5.r T3_1.r T4_0.r T5_3.l ([0, 2242798931577712598, 2386914532296826774] ++ tail) = some tail from by
      intro tail
      rfl) suffix982
  | decide +kernel

theorem ok_root_1_0_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_5.r T3_1.r T4_0.r T5_3.r suffix982 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.l T2_5.r T3_1.r T4_0.r T5_3.r ([1141295091793760254] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_1_0_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.r T2_5.l T3_1.l T4_0.l T5_3.l suffix983 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_4.r T2_5.l T3_1.l T4_0.l T5_3.l ([1616590537254510590] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_1_0_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.r T2_5.l T3_1.l T4_0.l T5_3.r suffix984 = some suffix985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_4.r T2_5.l T3_1.l T4_0.l T5_3.r ([648514504352443614] ++ tail) = some tail from by
      intro tail
      rfl) suffix985
  | decide +kernel

theorem ok_root_1_0_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.r T2_5.l T3_1.l T4_0.r T5_3.l suffix985 = some suffix986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_4.r T2_5.l T3_1.l T4_0.r T5_3.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix986
  | decide +kernel

theorem ok_root_1_0_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.r T2_5.l T3_1.l T4_0.r T5_3.r suffix986 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_4.r T2_5.l T3_1.l T4_0.r T5_3.r ([1742440063864958182] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_1_0_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.r T2_5.l T3_1.r T4_0.l T5_3.l suffix987 = some suffix988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_4.r T2_5.l T3_1.r T4_0.l T5_3.l ([2301336660895907726] ++ tail) = some tail from by
      intro tail
      rfl) suffix988
  | decide +kernel

theorem ok_root_1_0_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.r T2_5.l T3_1.r T4_0.l T5_3.r suffix988 = some suffix989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_4.r T2_5.l T3_1.r T4_0.l T5_3.r ([2345687242132953978] ++ tail) = some tail from by
      intro tail
      rfl) suffix989
  | decide +kernel

theorem ok_root_1_0_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.r T2_5.l T3_1.r T4_0.r T5_3.l suffix989 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.l.v) T1_4.r T2_5.l T3_1.r T4_0.r T5_3.l ([3101846737443102278] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_1_0_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.r T2_5.l T3_1.r T4_0.r T5_3.r suffix990 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_4.r T2_5.l T3_1.r T4_0.r T5_3.r ([2939462846464924314] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_1_0_3_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.l.l T4_0.l.l T5_3.l.l suffix992 = some suffix993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.l.l T4_0.l.l T5_3.l.l ([116209589157845978] ++ tail) = some tail from by
      intro tail
      rfl) suffix993
  | decide +kernel

theorem ok_root_1_0_3_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.l.l T4_0.l.l T5_3.l.r suffix993 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.l.l T4_0.l.l T5_3.l.r ([8105863797349178] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_1_0_3_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.l.l T4_0.l.r T5_3.l.l suffix994 = some suffix995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.l.l T4_0.l.r T5_3.l.l ([538963014355352678] ++ tail) = some tail from by
      intro tail
      rfl) suffix995
  | decide +kernel

theorem ok_root_1_0_3_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.l.l T4_0.l.r T5_3.l.r suffix995 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.l.l T4_0.l.r T5_3.l.r ([223834185892764750] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_1_0_3_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.l.r T4_0.l.l T5_3.l.l suffix996 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.l.r T4_0.l.l T5_3.l.l ([1044343881809293310] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_1_0_3_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.l.r T4_0.l.l T5_3.l.r suffix997 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.l.r T4_0.l.l T5_3.l.r ([0, 739, 739, 206677843617249722, 739, 739, 739, 739, 739, 739, 739, 739, 739, 404677914886404330, 17, 739, 242266647543413210, 504390536413575258, 17, 739, 143838254460828194, 739, 739, 739, 739, 739, 369168387558864842, 739, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

theorem ok_root_1_0_3_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.l.r T4_0.l.r T5_3.l.l suffix1026 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.l T3_1.l.r T4_0.l.r T5_3.l.l ([0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_1_0_3_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.l.r T4_0.l.r T5_3.l.r suffix1053 = some suffix1075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.l T3_1.l.r T4_0.l.r T5_3.l.r ([0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 178798189627775802, 739, 305013328277208158, 739, 739, 739, 739, 739, 739, 739, 739, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix1075
  | decide +kernel

theorem ok_root_1_0_3_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.l.l T4_0.l.l T5_3.l.l suffix1075 = some suffix1076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.l.l T4_0.l.l T5_3.l.l ([7938832435510042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1076
  | decide +kernel

theorem ok_root_1_0_3_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.l.l T4_0.l.l T5_3.l.r suffix1076 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.l.l T4_0.l.l T5_3.l.r ([7881975842757210] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_1_0_3_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.l.l T4_0.l.r T5_3.l.l suffix1077 = some suffix1078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.l.l T4_0.l.r T5_3.l.l ([124508703477873806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1078
  | decide +kernel

theorem ok_root_1_0_3_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.l.l T4_0.l.r T5_3.l.r suffix1078 = some suffix1079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.l.l T4_0.l.r T5_3.l.r ([7468156146416610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1079
  | decide +kernel

theorem ok_root_1_0_3_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.l.r T4_0.l.l T5_3.l.l suffix1079 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.l.v) T1_4.r.l T2_5.r.r T3_1.l.r T4_0.l.l T5_3.l.l ([0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel

theorem ok_root_1_0_3_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.l.r T4_0.l.l T5_3.l.r suffix1112 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_5.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_3.l.r.v) T1_4.r.l T2_5.r.r T3_1.l.r T4_0.l.l T5_3.l.r ([0, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739, 739] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
