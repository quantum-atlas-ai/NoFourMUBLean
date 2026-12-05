import MUB6Joint.FirstArithmetic.Parts.Slab06_02.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_6.v).add T2_2.v).add v.v) T1_6 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([682972720017442810, 1400615694250207138, 0, 1229478461457393714, 1490352833900489218] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2777795673936011270, 17, 0, 2783220804200622338, 2553537635111335638] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix10 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([8230845098195426, 7584554987801242, 2733682768340967974, 2724376671588304538, 2760704003755566938, 3592748020080143114, 9, 4078485177463057694] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix18 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([13, 4185515317417364974, 4003706932852173634, 4608916173599340122, 4609636990314475958, 4508952056269265234, 4113660034409227786, 2882721582968409750, 897349331686625278, 0, 0, 7013134491176102, 21, 7786933695769154, 21, 4610297731062348870, 4132969341577890410, 4429923557980323222, 0, 3860621101653174962, 4492509506423399882, 4384809724167569414] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix40 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([4608888884285754438, 3571361300555262602, 4608362213235364986, 4123143175893569542, 3389189138504712198, 4454064985676060714, 4194364188039574570, 4194531434511060998, 3116496579925527234, 3414814842403485858, 3491802646219450618, 0, 5746507293492906, 0, 159299851676132522, 9, 9, 1032881575319705386, 0, 21, 0, 9, 21, 150767907732153246, 60678537747063606, 0, 7426594265803170, 21, 3790062788408252810, 21, 4312787203290831554, 0, 4409145410978802402, 4609339205942194686, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix75 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 2270461197477345194, 0, 0, 9, 0, 7461830769223130, 7040150779381250] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix83 = some suffix85 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix85
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix85 = some suffix85 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix85
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix85 = some suffix87 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([3119947606956970438, 2425007287287421466] ++ tail) = some tail from by
      intro tail
      rfl) suffix87
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix87 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3416933251806298118, 0, 3102680489589559302, 3308883200951980766, 3728135350176268294, 3444725894864703782, 1, 3610927377263800326, 13, 0, 2273507693178131802, 2444182864296679050, 0, 5, 2533331963331597270, 1876589269645374658, 2443699775485849998, 0, 0, 1109149212265235478, 348795237109330198, 1, 0, 2848573958707859462, 2399068396979091562, 3405529175878400234, 3844908011044774094, 0, 13, 3773356750700331302, 2912984530728146042, 0, 2146901488629192650] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_2.v).add T3_10.v).add v.v) T1_6 T2_2 T3_10 v L5

noncomputable def run_root_10_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_2.v).add T3_10.v).add T4_0.v).add v.v) T1_6 T2_2 T3_10 T4_0 v

theorem ok_root_10_0_0 : run_root_10_0 T5_0 suffix120 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_10_0_1 : run_root_10_0 T5_1 suffix120 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_10_0_2 : run_root_10_0 T5_2 suffix120 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_10_0_3 : run_root_10_0 T5_3 suffix120 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_10_0_4 : run_root_10_0 T5_4 suffix120 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_10_0_5 : run_root_10_0 T5_5 suffix120 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_10_0_6 : run_root_10_0 T5_6 suffix120 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_6 ([3961956680990064646] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_10_0_7 : run_root_10_0 T5_7 suffix121 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_7 ([0, 2769704130276331526, 2832252388085522438, 3980618394840506374, 0, 3363722029312778246, 2616591268654289270, 17, 13, 2508082776008791482, 3881609657639715022, 3301138514359530126, 17, 17, 13, 3264115484003311622, 2408387858408972894, 1949917896941290070, 3692035501673308166, 0, 1, 3147566660040126470, 1, 17, 17, 3102652679619043334, 1, 2120657983877701638, 4070364378641932294, 4079917386940534790, 1, 4250265999834767366, 4044046106787700742, 0, 17, 17, 17, 17, 17, 17, 1, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3584344607421202438, 3346172848256671902, 17, 17, 17, 4034501814205530118, 4053096411621408774, 1, 3020626315819089926, 1, 3327261764124819462, 2643154842220003334, 3101861477706063878, 2715511244908561450, 0, 17, 17, 3256099473652417278, 17, 2760431857964875782, 2570878084732911646, 1659830851374989318] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_10_0_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_8.l.v) T1_6.l T2_2.l T3_10.l T4_0.l T5_8.l suffix195 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_8.l.v) T1_6.l T2_2.l T3_10.l T4_0.l T5_8.l ([1427631536672347258] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_10_0_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_8.r.v) T1_6.l T2_2.l T3_10.l T4_0.l T5_8.r suffix196 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_8.r.v) T1_6.l T2_2.l T3_10.l T4_0.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_10_0_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_8.l.v) T1_6.l T2_2.l T3_10.l T4_0.r T5_8.l suffix196 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_8.l.v) T1_6.l T2_2.l T3_10.l T4_0.r T5_8.l ([1796934690847421014] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_10_0_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_8.r.v) T1_6.l T2_2.l T3_10.l T4_0.r T5_8.r suffix197 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_8.r.v) T1_6.l T2_2.l T3_10.l T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_10_0_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_8.l.v) T1_6.l T2_2.l T3_10.r T4_0.l T5_8.l suffix197 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_8.l.v) T1_6.l T2_2.l T3_10.r T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_10_0_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_8.r.v) T1_6.l T2_2.l T3_10.r T4_0.l T5_8.r suffix197 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_8.r.v) T1_6.l T2_2.l T3_10.r T4_0.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_10_0_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_8.l.v) T1_6.l T2_2.l T3_10.r T4_0.r T5_8.l suffix197 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_8.l.v) T1_6.l T2_2.l T3_10.r T4_0.r T5_8.l ([963768055569580958] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_10_0_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_8.r.v) T1_6.l T2_2.l T3_10.r T4_0.r T5_8.r suffix198 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_8.r.v) T1_6.l T2_2.l T3_10.r T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_10_0_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_8.l.v) T1_6.l T2_2.r T3_10.l T4_0.l T5_8.l suffix198 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_8.l.v) T1_6.l T2_2.r T3_10.l T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_10_0_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_8.r.v) T1_6.l T2_2.r T3_10.l T4_0.l T5_8.r suffix198 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_8.r.v) T1_6.l T2_2.r T3_10.l T4_0.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_10_0_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_8.l.v) T1_6.l T2_2.r T3_10.l T4_0.r T5_8.l suffix198 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_8.l.v) T1_6.l T2_2.r T3_10.l T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_10_0_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_8.r.v) T1_6.l T2_2.r T3_10.l T4_0.r T5_8.r suffix198 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_8.r.v) T1_6.l T2_2.r T3_10.l T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_10_0_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_8.l.v) T1_6.l T2_2.r T3_10.r T4_0.l T5_8.l suffix198 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_8.l.v) T1_6.l T2_2.r T3_10.r T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_10_0_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_8.r.v) T1_6.l T2_2.r T3_10.r T4_0.l T5_8.r suffix198 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_8.r.v) T1_6.l T2_2.r T3_10.r T4_0.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_10_0_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_8.l.v) T1_6.l T2_2.r T3_10.r T4_0.r T5_8.l suffix198 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_8.l.v) T1_6.l T2_2.r T3_10.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_10_0_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_8.r.v) T1_6.l T2_2.r T3_10.r T4_0.r T5_8.r suffix198 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_8.r.v) T1_6.l T2_2.r T3_10.r T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_10_0_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_8.l.v) T1_6.r T2_2.l T3_10.l T4_0.l T5_8.l suffix198 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_8.l.v) T1_6.r T2_2.l T3_10.l T4_0.l T5_8.l ([0, 1616211309546706490, 17, 1043902725559678130, 1634005985490114730, 2102309574609475450, 5, 1508704918532700250, 720047176243223282, 1124708033512593298, 1417406825204717042, 611121755095922946, 540071312393070218, 8074373228132794] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_10_0_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_8.r.v) T1_6.r T2_2.l T3_10.l T4_0.l T5_8.r suffix212 = some suffix213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.l.v).add T5_8.r.v) T1_6.r T2_2.l T3_10.l T4_0.l T5_8.r ([1309407545344923954] ++ tail) = some tail from by
      intro tail
      rfl) suffix213
  | decide +kernel

theorem ok_root_10_0_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_8.l.v) T1_6.r T2_2.l T3_10.l T4_0.r T5_8.l suffix213 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_8.l.v) T1_6.r T2_2.l T3_10.l T4_0.r T5_8.l ([0, 2156642921644823578, 5, 2931217686782284030, 1508704502911030546, 504182047636461762, 2166229430543684246, 1008654956695131906, 1480743093741023646, 477381300757774790, 8214819279673130, 1517149057718042630, 8487430160970826, 0, 5, 5, 5, 5, 5, 5, 1161145849167590498, 5, 2156014756858302798, 5, 5, 5, 5, 5, 1841567624505414970, 5, 3389930101721272974, 5, 5, 0, 4321909534269379682, 5, 4609497503724270582, 3326131919435689990, 2290022462219359570, 1, 5, 5, 5, 4609356310709564978, 5, 4608245748822331982, 4609402017851740446, 5, 4608891191722779206, 4140138625163597250, 5, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 8883433741023210, 17, 17, 17, 17, 3436243059594615082, 5, 17, 17, 17, 17, 261207620550236994, 2445452834398479322, 1877986032087995950, 17, 17, 17, 17, 1183917246842411546, 0, 3737984454326015266, 5, 4610794037858562990, 3529459760468334666, 17, 17, 17, 17, 2553047181138837510, 1125292021980861770, 3493326908410183686, 2777210863625441910, 17, 17, 2814747286236848166, 1634804176423888026, 4611242071012431770, 5, 4610243964016019090, 4321854975593421314, 17, 17, 4061670725811455858, 3466922896852359802, 1531, 1531, 4610069163184382310, 1531, 1531, 1531, 3035423183702757554, 1531, 0, 5, 17, 5, 5, 1704826266420517034, 8521578854341362, 5, 377851486903736882, 5, 5, 5, 5, 5, 5, 2596300656130136618, 576246788701298102, 5, 1832055571151330326, 5, 0, 13, 1, 1016261003070661534, 385633910497937002, 1587839924082303414, 889632448845047034, 13, 5, 2586636287248310902, 5, 1335990188150154250, 592737920663557954, 2074096742333694414, 1227217703036237242, 13, 13, 1, 13, 13, 13, 13, 1069398201747457186, 998184895467493290, 0, 1, 1578155426700116766, 3509183718039289902, 5, 3028252615543144454, 2172208365341012862, 1, 3459371169357459726, 1, 1649861176736678678, 1, 1686786772048024962, 0, 17, 17, 836763530477936966, 7868077561087274, 17, 17, 17, 17, 1, 232529115152958506, 17, 531028928452699142, 8127252530587618, 1774417374805692554, 1098877418644865782, 17, 17, 17, 8733521189152594, 629241705574876030, 7612981820966426, 1106315403097268638, 394588332910118042, 17, 17, 359751405083349326, 7986437582841178, 8197355849996426, 0, 1, 637958635293967038, 1659651056853237766, 17, 8461212276802566, 1, 530764497722376198, 1, 7806418776736422, 1, 1531, 1531, 2808819309522542598, 1531, 1531, 1531, 1531, 1531, 1, 979598888017019574, 1776137888214269990, 1228409168238497798, 7934056447091302, 1, 962138368306126854, 0, 7190581898680106, 9, 7814304864118770, 7488690785012202, 7708907016570418, 9, 96954934172902762, 7445298345354818, 7225705710421058, 88105799154407642, 5, 1559981763135256306, 9, 585466018240468218, 7532422326205290, 1531, 7259632641022882, 231851816891262490, 6618715610093810, 933771244515623994, 7436459327686370, 7207469144541474, 7111356731630730, 6882160272492650] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_10_0_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_8.r.v) T1_6.r T2_2.l T3_10.l T4_0.r T5_8.r suffix463 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.l.v).add T4_0.r.v).add T5_8.r.v) T1_6.r T2_2.l T3_10.l T4_0.r T5_8.r ([0, 5, 7682449711045314, 7620607168780874] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_10_0_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_8.l.v) T1_6.r T2_2.l T3_10.r T4_0.l T5_8.l suffix467 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_8.l.v) T1_6.r T2_2.l T3_10.r T4_0.l T5_8.l ([441351807098202266] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_10_0_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_8.r.v) T1_6.r T2_2.l T3_10.r T4_0.l T5_8.r suffix468 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.l.v).add T5_8.r.v) T1_6.r T2_2.l T3_10.r T4_0.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_10_0_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_8.l.v) T1_6.r T2_2.l T3_10.r T4_0.r T5_8.l suffix468 = some suffix559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_8.l.v) T1_6.r T2_2.l T3_10.r T4_0.r T5_8.l ([0, 17, 17, 17, 549436614905989154, 819653450922148286, 8460126455031386, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 5, 17, 17, 17, 1184442783328361582, 215931584572948478, 17, 17, 17, 17, 648516938902865354, 8301959334938954, 0, 17, 17, 17, 17, 17, 1, 17, 17, 2094171516881252702, 1409624036134122086, 17, 17, 17, 558445662840631382, 8504917160166522, 1, 8751405509890166, 17, 17, 0, 17, 17, 7787311170816426, 17, 21, 7770392876049818, 17, 7967381692746578, 828659607652430938, 7949532278205290, 17, 17, 17, 17, 7924079346763682, 21, 7888929661650458, 7488518827534546, 17, 17, 21, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix559
  | decide +kernel

theorem ok_root_10_0_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_8.r.v) T1_6.r T2_2.l T3_10.r T4_0.r T5_8.r suffix559 = some suffix563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.l.v).add T3_10.r.v).add T4_0.r.v).add T5_8.r.v) T1_6.r T2_2.l T3_10.r T4_0.r T5_8.r ([0, 8995194263469358, 7874860086012490, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix563
  | decide +kernel

theorem ok_root_10_0_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_8.l.v) T1_6.r T2_2.r T3_10.l T4_0.l T5_8.l suffix563 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_8.l.v) T1_6.r T2_2.r T3_10.l T4_0.l T5_8.l ([701629153787483474] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_10_0_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_8.r.v) T1_6.r T2_2.r T3_10.l T4_0.l T5_8.r suffix564 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.l.v).add T5_8.r.v) T1_6.r T2_2.r T3_10.l T4_0.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_10_0_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_8.l.v) T1_6.r T2_2.r T3_10.l T4_0.r T5_8.l suffix564 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_8.l.v) T1_6.r T2_2.r T3_10.l T4_0.r T5_8.l ([0, 13, 628458854812751450, 1, 638380846820090502, 7498203794032394, 1525193582793981958, 7322420073104410] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_10_0_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_8.r.v) T1_6.r T2_2.r T3_10.l T4_0.r T5_8.r suffix572 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.l.v).add T4_0.r.v).add T5_8.r.v) T1_6.r T2_2.r T3_10.l T4_0.r T5_8.r ([7682510138849186] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_10_0_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_8.l.v) T1_6.r T2_2.r T3_10.r T4_0.l T5_8.l suffix573 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_8.l.v) T1_6.r T2_2.r T3_10.r T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_10_0_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_8.r.v) T1_6.r T2_2.r T3_10.r T4_0.l T5_8.r suffix573 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.l.v).add T5_8.r.v) T1_6.r T2_2.r T3_10.r T4_0.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_10_0_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_8.l.v) T1_6.r T2_2.r T3_10.r T4_0.r T5_8.l suffix573 = some suffix577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_8.l.v) T1_6.r T2_2.r T3_10.r T4_0.r T5_8.l ([0, 21, 548936812961103878, 7761180473165354] ++ tail) = some tail from by
      intro tail
      rfl) suffix577
  | decide +kernel

theorem ok_root_10_0_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_8.r.v) T1_6.r T2_2.r T3_10.r T4_0.r T5_8.r suffix577 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_2.r.v).add T3_10.r.v).add T4_0.r.v).add T5_8.r.v) T1_6.r T2_2.r T3_10.r T4_0.r T5_8.r ([7470239690475698] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_10_0_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_2.v).add T3_10.v).add T4_0.v).add T5_8.v) T1_6 T2_2 T3_10 T4_0 T5_8 suffix194 = some suffix578 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_2 T3_10 T4_0 T5_8 suffix195 = some suffix578
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix197)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix196)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix196)
            · exact ok_root_10_0_8_b0
            · exact ok_root_10_0_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix197)
            · exact ok_root_10_0_8_b2
            · exact ok_root_10_0_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix197)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix197)
            · exact ok_root_10_0_8_b4
            · exact ok_root_10_0_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
            · exact ok_root_10_0_8_b6
            · exact ok_root_10_0_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
            · exact ok_root_10_0_8_b8
            · exact ok_root_10_0_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
            · exact ok_root_10_0_8_b10
            · exact ok_root_10_0_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
            · exact ok_root_10_0_8_b12
            · exact ok_root_10_0_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix198)
            · exact ok_root_10_0_8_b14
            · exact ok_root_10_0_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix563)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix467)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix213)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix212)
            · exact ok_root_10_0_8_b16
            · exact ok_root_10_0_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
            · exact ok_root_10_0_8_b18
            · exact ok_root_10_0_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
            · exact ok_root_10_0_8_b20
            · exact ok_root_10_0_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix559)
            · exact ok_root_10_0_8_b22
            · exact ok_root_10_0_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix573)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix564)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix564)
            · exact ok_root_10_0_8_b24
            · exact ok_root_10_0_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix572)
            · exact ok_root_10_0_8_b26
            · exact ok_root_10_0_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix573)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix573)
            · exact ok_root_10_0_8_b28
            · exact ok_root_10_0_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix577)
            · exact ok_root_10_0_8_b30
            · exact ok_root_10_0_8_b31

theorem ok_root_10_0_9 : run_root_10_0 T5_9 suffix578 = some suffix579 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix579
  | decide +kernel

theorem ok_root_10_0_10 : run_root_10_0 T5_10 suffix579 = some suffix579 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix579
  | decide +kernel

theorem ok_root_10_0_11 : run_root_10_0 T5_11 suffix579 = some suffix579 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix579
  | decide +kernel

theorem ok_root_10_0 : run_root_10 T4_0 suffix120 = some suffix579 := by
  have h12 : allH [] run_root_10_0 suffix579 = some suffix579 := rfl
  have h11 := prepend (f := run_root_10_0) ok_root_10_0_11 h12
  have h10 := prepend (f := run_root_10_0) ok_root_10_0_10 h11
  have h9 := prepend (f := run_root_10_0) ok_root_10_0_9 h10
  have h8 := prepend (f := run_root_10_0) ok_root_10_0_8 h9
  have h7 := prepend (f := run_root_10_0) ok_root_10_0_7 h8
  have h6 := prepend (f := run_root_10_0) ok_root_10_0_6 h7
  have h5 := prepend (f := run_root_10_0) ok_root_10_0_5 h6
  have h4 := prepend (f := run_root_10_0) ok_root_10_0_4 h5
  have h3 := prepend (f := run_root_10_0) ok_root_10_0_3 h4
  have h2 := prepend (f := run_root_10_0) ok_root_10_0_2 h3
  have h1 := prepend (f := run_root_10_0) ok_root_10_0_1 h2
  have h0 := prepend (f := run_root_10_0) ok_root_10_0_0 h1
  exact h0

theorem ok_root_10_1 : run_root_10 T4_1 suffix579 = some suffix731 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([3538406995728515078, 0, 0, 4339844896221888518, 4169485859912900614, 0, 1, 3855077533144211630, 4079782294115041286, 1, 0, 2112054199764262918, 1301537409554284990, 0, 2922648831991578630, 1733795339871196282, 4610060720271601862, 0, 4609998120482431926, 4476151425555547070, 3728210840647309258, 4158935713112748230, 1, 3345960057690779654, 4609751529045640698, 4609548876025125002, 4421413338602899074, 3934756298613090602, 13, 13, 4609453308084093494, 4609074810831082690, 4610661898359251334, 4367378940248962322, 1, 4609742415771034746, 2787082377820641002, 4610705459389087750, 3483449368971272198, 0, 1, 3860898422933692422, 1, 2399303296869781510, 1, 1, 0, 9, 9, 1980151902533477126, 9, 9, 699900646418759830, 0, 0, 2175235461618615014, 1134903905462937194, 17, 17, 1, 8987428964319974, 0, 17, 17, 17, 17, 3247091095005282774, 17, 17, 17, 17, 13, 13, 17, 17, 17, 3792026631211180846, 3066647887482816258, 4394910709984059942, 3736980544854828498, 17, 17, 17, 17, 1949895918645086290, 3408596004459553670, 2624723379224643322, 17, 1553473597779921194, 13, 13, 0, 1044692574459920390, 17, 2940302537371267078, 1859768087312703494, 3363217965287325702, 17, 17, 1, 2436443616347968142, 1417493442097860614, 693552497192104182, 1, 0, 8451322007086354, 9, 17, 468371178002032282, 7931417074572170, 2381432689863959438, 9, 639507876580427858, 8537977040481122, 1436644199379576410, 8976558686776170, 7831854512513742, 7286200672618434, 1290688820591157254, 8512756255556922, 7883818918824042, 8952200775880838, 7865978216122114, 3011858171542708230, 1949315746746270166, 1697853595647353646, 297233829014841074, 2427436031468965974, 1247228823794771146, 0, 819510073952148486, 729270886138891146, 13, 8010461611354490, 8212324462635490, 107650993015130290, 2354393052684526406, 1543683547240572682, 0, 916539011367944198, 0, 1, 7866433801970198, 1416999909079138310, 8195565077529866, 143742526287228934, 0, 7312125204637586, 21, 1, 683008531455120426, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix731
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix731 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix732 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix732 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix732 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix732 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix732 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix732 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix732 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([674155983873766166] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix733 = some suffix734 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix734
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix734 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix120 = some suffix736 := by
  have h12 : allH [] run_root_10 suffix736 = some suffix736 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

theorem ok_root_11 : run_root T3_11 suffix736 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 369291525519722538, 0, 0, 1364208064603457050, 575638325707671746, 1885965914594723290, 1336381624721852418, 7504290657503258, 133841634892985866, 0, 0, 386086919293974498] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_6.v).add T2_2.v) T1_6 T2_2 L3 L4 L5 suffix0 = some suffix749 := by
  have h12 : allH [] run_root suffix749 = some suffix749 := rfl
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


end MUB6Joint.Seed0Native.Slab06_02
