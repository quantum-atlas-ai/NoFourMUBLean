import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell08_07
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_7.v).add v.v) T1_8 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 2831031343524895394, 1836467027231110174, 2804194850285558682, 2992652529709357962, 2786898178144738034, 2516709241499163098, 2544247923521715066, 2031119736611887698, 0, 2075565698735598042] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix11 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([3129399748457405042, 3012104745411156266, 0, 0, 3165815041085766186, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix17 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3444203559715871058, 3601979020150839394, 0, 3362818623780427698, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix22 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4609488050916873054, 3925124577232210066, 13, 3817974979178272978, 3236531230787971802, 4187367059979507634, 13, 3817733077406177442, 4240492571131909626, 0, 13, 4402814001462212570] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix34 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([21, 21, 4321529305936156922, 4204453306993187442, 3299150617130732250, 3407193027412323082, 3119446436661410754, 2875996969784478698, 2813655064281882230, 2047721666491207366, 13, 21, 7654183853207254, 1399247300573392790, 13, 3474966924358158642, 21, 0, 0, 3154781191300771838, 3627359355102670846, 3370909143561636878, 4095584063792294450, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix59 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([21, 3744690320639863730, 2966033778018429906, 2200949607038619110, 2245624963381800006, 206184825804189422, 2191564175617240010, 21, 21, 2804292518564663294, 0, 3771483219348499662, 3623789239081799182, 4329578157529903102] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix73 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3871242194998830586, 3425852007639516594, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix79 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 3118728669202612230, 3433927721159958534, 0, 2946801111447766074, 3108806978068027250, 3351038065559738938, 0, 1759054895731710602, 2874813884329131118, 4024487461343995162, 0, 0, 4096852471961101650, 0, 9, 3129313824884535302, 9, 3201309708832477190, 3683352906585812998, 3273191141271498758, 3863443711521550342, 3399265207643762694, 9, 4033908223000195342, 0, 9, 2625007517955207806, 2147643644128978130, 9, 2525849152725988078, 1868385360169370994, 9, 9, 3075718920685879934, 3084814201390141446, 2508503291971904462, 3102775419354473166, 2193250939922875954, 0, 2822813388788903942, 2445056480391393286, 17, 2768875557448585222, 2292013043250360422, 9, 9, 2921804799672160262, 2426813640800727302, 2958017490979385350, 17, 3182920747319816198, 4413524980936918318, 0, 17, 17, 17, 1697362674431120402, 873415349502007106, 17, 3476776731116398394, 9, 0, 9, 9, 21, 3453203458893205526, 0, 9, 3895079817540249770, 0, 1166035207999580042, 1337567733097703602, 0, 3020756689112764422, 3146786680970743814, 3754350855486451718, 0, 2814026941675597830, 2444837702926754406, 2759983694548987910, 0, 1840906434288161874, 1426575423188637226, 2209995050165457606, 1768563345183880490, 9, 2263739255840363554, 2084347044641362526, 2633465416680067078, 1850318047663731366, 1237846373994771826, 2354483866086928494, 1696879593689347078, 1975948461001495602, 1453570692803196546, 2435016753399165566, 1894505938219652482, 2885411558214590470, 0, 1, 13, 1, 2497883241977377070, 1, 3119027605810778118, 2632340397224022958, 2876457297422504814, 0, 9, 9, 3136115022298444966, 4610074818464870978, 3139007991657349174, 0, 2732785522668343302, 2894703702788599814, 2615858843384311814, 1, 2894646665639604230, 2993656123451215878, 3038612517346234374, 2777742594128384006, 3155433437720424454, 3074483190832386054, 3029837693794496518, 2850089438228664326, 3065840154208038918, 3236708933736706054, 4610975610243756878, 3353644323356962822, 0, 2256099187818795014, 2867682843368386566, 2282955313183580390, 2976877791285408662, 2287827409171047890, 3656653599851581446, 2760706143272870514, 2507483279863026190, 3548567310707889246, 1273901765450745434, 4534438652201926662, 3120242472060888126, 3355179503453922290, 17, 4219870997266079774, 2355380236818527306, 3435549855637282822, 4165827886445798514, 1427639562742306994, 4610932527681937926, 3593312976997717134, 0, 1, 1, 0, 1, 3056426044709216262, 1, 3434138400791416838, 3520218414575178374, 4337335874658845270, 1, 3826364566212711086, 4023889518198603782, 4169127556173271574, 0, 9, 9, 3398241595973971974, 21, 4610197606643250486, 3870811247875321862, 9, 0, 9, 9, 3046811810804413094, 2389040644617586490, 4525302788611458622, 3489611557590014090, 4610088484542796874, 3948451383815968274, 9, 4571215190998812194, 0, 0, 4068100238910803974, 3378570530287167090, 4607946671557345798, 4564811592385958766, 0, 0, 791665538989877250, 1191918523466180810, 0, 13, 13, 13, 2550915351182960666, 1724341405721041018, 2907931145951777898, 5, 0, 0, 2657871445430483850, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_7.v).add T3_8.v).add v.v) T1_8 T2_7 T3_8 v L5

noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_8.v).add T4_0.v).add v.v) T1_8 T2_7 T3_8 T4_0 v

theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix288 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

theorem ok_root_8_0_1 : run_root_8_0 T5_1 suffix288 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix288 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix288 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_8_0_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.l T4_0.l T5_4.l suffix290 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.l T4_0.l T5_4.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_8_0_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.l T4_0.l T5_4.r suffix291 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.l T4_0.l T5_4.r ([0, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_8_0_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.l T4_0.r T5_4.l suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_8_0_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.l T4_0.r T5_4.r suffix298 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_8_0_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.r T4_0.l T5_4.l suffix298 = some suffix299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.r T4_0.l T5_4.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix299
  | decide +kernel

theorem ok_root_8_0_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.r T4_0.l T5_4.r suffix299 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.r T4_0.l T5_4.r ([0, 1, 1, 1, 1, 1, 1, 0, 1, 743, 1, 1, 1, 743, 1, 1, 743, 1, 743, 1, 743, 743, 1, 1, 1, 0, 743, 279, 743, 1, 279, 279, 279, 743, 279, 743, 279, 279, 279, 279, 279, 279, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_8_0_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.r T4_0.r T5_4.l suffix342 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.l T3_8.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_8_0_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.r T4_0.r T5_4.r suffix342 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.l T3_8.r T4_0.r T5_4.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_8_0_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.l T4_0.l T5_4.l suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.l T4_0.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_8_0_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.l T4_0.l T5_4.r suffix343 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.l T4_0.l T5_4.r ([0, 1, 3698646782926499846, 3680065413946364534] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_8_0_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.l T4_0.r T5_4.l suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_8_0_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.l T4_0.r T5_4.r suffix347 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_8_0_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.r T4_0.l T5_4.l suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.r T4_0.l T5_4.l ([3002091543293407238] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_8_0_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.r T4_0.l T5_4.r suffix348 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.r T4_0.l T5_4.r ([0, 2821526284918583630, 2425745619982217694, 2371429908610904998, 3181989297556992006, 3127665326519373830, 1, 2939225599819698182, 2614975651735662750, 1, 1, 3289706767449059382, 3064140354576839222, 2902942162209468606, 2542522679701795438, 3361500496236761094] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_8_0_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.r T4_0.r T5_4.l suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.l T2_7.r T3_8.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_8_0_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.r T4_0.r T5_4.r suffix364 = some suffix365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.l T2_7.r T3_8.r T4_0.r T5_4.r ([3136320318754136070] ++ tail) = some tail from by
      intro tail
      rfl) suffix365
  | decide +kernel

theorem ok_root_8_0_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.l T4_0.l T5_4.l suffix365 = some suffix366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.l T4_0.l T5_4.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix366
  | decide +kernel

theorem ok_root_8_0_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.l T4_0.l T5_4.r suffix366 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.l T4_0.l T5_4.r ([0, 1, 1, 1, 3384238797907165190, 1, 1, 1, 4473563103515738118] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_8_0_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.l T4_0.r T5_4.l suffix375 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_8_0_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.l T4_0.r T5_4.r suffix375 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_8_0_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.r T4_0.l T5_4.l suffix375 = some suffix376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.r T4_0.l T5_4.l ([3038436150196740102] ++ tail) = some tail from by
      intro tail
      rfl) suffix376
  | decide +kernel

theorem ok_root_8_0_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.r T4_0.l T5_4.r suffix376 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.r T4_0.l T5_4.r ([0, 1, 1, 1, 1, 0, 1, 1, 743, 1, 743, 1, 743, 743, 743, 1, 687, 1, 687, 1, 1, 687, 1, 1, 687, 1, 1, 1, 1, 0, 743, 743, 743, 279, 743, 743, 279, 279, 279, 279, 279, 279, 279, 1, 743, 1, 1, 743, 1, 279, 687, 279, 279, 279, 279, 279, 279, 1, 1, 1, 1, 1, 1, 0, 1, 687, 1, 1, 687, 1, 687, 687, 1, 687, 687, 1, 1, 1, 687, 1, 687, 1, 687, 687, 1, 1, 687, 687, 1, 687, 1, 3254766433308086278, 0, 1, 687, 1, 1, 2840887364990747318, 1, 1, 687, 1, 1, 279, 687, 279, 279, 1, 687, 1, 1, 2885703459211060242, 1, 3601630715792211974, 687, 1, 1, 3237072190753939710, 687, 1, 3484387540728136158, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_8_0_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.r T4_0.r T5_4.l suffix499 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.l T3_8.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_8_0_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.r T4_0.r T5_4.r suffix499 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.l.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.l T3_8.r T4_0.r T5_4.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_8_0_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.l T4_0.l T5_4.l suffix500 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.l T4_0.l T5_4.l ([3361939649264033798] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_8_0_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.l T4_0.l T5_4.r suffix501 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.l T4_0.l T5_4.r ([0, 4282931627134264126, 3654269141926465542, 4274610265043787782, 1, 4049764182562091014, 4138816652977013582, 4246902238415377874, 3978369590989930502, 4607568092755075686, 1, 4607673705037561894, 4111794326375720434] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_8_0_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.l T4_0.r T5_4.l suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.l T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_8_0_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.l T4_0.r T5_4.r suffix514 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.l.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.l T4_0.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_8_0_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.r T4_0.l T5_4.l suffix514 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.r T4_0.l T5_4.l ([0, 1, 3128367456225521670, 3388943585511002118, 3173175140183347206, 3380296270969221126, 3245495844764684294, 3564495684142149638, 3326261974277746694] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_8_0_4_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.l T5_4.r.l suffix524 = some suffix525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.l T5_4.r.l ([3344083305224327174] ++ tail) = some tail from by
      intro tail
      rfl) suffix525
  | decide +kernel

theorem ok_root_8_0_4_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.l T5_4.r.r suffix525 = some suffix558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.l T5_4.r.r ([0, 1471, 3788964314769756166, 1, 1, 279, 743, 279, 743, 1471, 1471, 1, 4382450382034931718, 279, 743, 279, 279, 1471, 687, 1, 1, 1471, 687, 1, 1, 1471, 687, 1471, 1471, 1471, 687, 279, 1471] ++ tail) = some tail from by
      intro tail
      rfl) suffix558
  | decide +kernel

theorem ok_root_8_0_4_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.r T5_4.r.l suffix558 = some suffix559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.r T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix559
  | decide +kernel

theorem ok_root_8_0_4_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.r T5_4.r.r suffix559 = some suffix560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.l T4_0.l.r T5_4.r.r ([3879018201114042374] ++ tail) = some tail from by
      intro tail
      rfl) suffix560
  | decide +kernel

theorem ok_root_8_0_4_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.l T5_4.r.l suffix560 = some suffix561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.l T5_4.r.l ([3092347532474871814] ++ tail) = some tail from by
      intro tail
      rfl) suffix561
  | decide +kernel

theorem ok_root_8_0_4_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.l T5_4.r.r suffix561 = some suffix594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.l T5_4.r.r ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix594
  | decide +kernel

theorem ok_root_8_0_4_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.r T5_4.r.l suffix594 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.r T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_8_0_4_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.r T5_4.r.r suffix595 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.l T3_8.r.r T4_0.l.r T5_4.r.r ([3451967283531976710] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_8_0_4_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.l T5_4.r.l suffix596 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.l T5_4.r.l ([3537228499343011846] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_8_0_4_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.l T5_4.r.r suffix597 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.l T5_4.r.r ([0, 1471, 1471, 1471, 1471, 1471, 1471, 279, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_8_0_4_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.r T5_4.r.l suffix628 = some suffix628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.r T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix628
  | decide +kernel

theorem ok_root_8_0_4_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.r T5_4.r.r suffix628 = some suffix629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.l T4_0.l.r T5_4.r.r ([4301376612918734854] ++ tail) = some tail from by
      intro tail
      rfl) suffix629
  | decide +kernel

theorem ok_root_8_0_4_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.l T5_4.r.l suffix629 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.l T5_4.r.l ([3155081799868968966] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_8_0_4_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.l T5_4.r.r suffix630 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.l T5_4.r.r ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_8_0_4_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.r T5_4.r.l suffix663 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.r T5_4.r.l ([3415885915627139078] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_8_0_4_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.r T5_4.r.r suffix664 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.l T2_7.r.r T3_8.r.r T4_0.l.r T5_4.r.r ([3627045362687463430] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_8_0_4_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.l T5_4.r.l suffix665 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.l T5_4.r.l ([3582738429302034438] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_8_0_4_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.l T5_4.r.r suffix666 = some suffix699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.l T5_4.r.r ([0, 687, 687, 1, 1, 687, 687, 1, 687, 1471, 687, 1471, 1471, 1471, 687, 1471, 1471, 687, 687, 1, 687, 687, 687, 1, 687, 1471, 687, 4608094887649485022, 4607479556613727214, 687, 687, 1471, 687] ++ tail) = some tail from by
      intro tail
      rfl) suffix699
  | decide +kernel

theorem ok_root_8_0_4_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.r T5_4.r.l suffix699 = some suffix700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.r T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix700
  | decide +kernel

theorem ok_root_8_0_4_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.r T5_4.r.r suffix700 = some suffix701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.l T4_0.l.r T5_4.r.r ([4365160198749495302] ++ tail) = some tail from by
      intro tail
      rfl) suffix701
  | decide +kernel

theorem ok_root_8_0_4_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.l T5_4.r.l suffix701 = some suffix702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.l T5_4.r.l ([3299530175564468230] ++ tail) = some tail from by
      intro tail
      rfl) suffix702
  | decide +kernel

theorem ok_root_8_0_4_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.l T5_4.r.r suffix702 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.l T5_4.r.r ([0, 279, 687, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 687, 687, 1, 687, 3345088384689410054, 687, 279, 279, 1471, 687, 1471, 687, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_8_0_4_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.r T5_4.r.l suffix735 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.r T5_4.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_8_0_4_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.r T5_4.r.r suffix736 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.l T3_8.r.r T4_0.l.r T5_4.r.r ([3771695868288860166] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_8_0_4_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.l T5_4.r.l suffix737 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.l T5_4.r.l ([3906285754182176774] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_0_4_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.l T5_4.r.r suffix738 = some suffix771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.l T5_4.r.r ([0, 1471, 687, 1471, 1471, 1471, 687, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 687, 1471, 1471, 1471, 687, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471, 1471] ++ tail) = some tail from by
      intro tail
      rfl) suffix771
  | decide +kernel

theorem ok_root_8_0_4_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.r T5_4.r.l suffix771 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.r T5_4.r.l ([4005065913575358470] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

theorem ok_root_8_0_4_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.r T5_4.r.r suffix772 = some suffix773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.l T4_0.l.r T5_4.r.r ([4607304269750755726] ++ tail) = some tail from by
      intro tail
      rfl) suffix773
  | decide +kernel

theorem ok_root_8_0_4_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.l T5_4.r.l suffix773 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.l T5_4.r.l ([0, 1471, 1471, 1, 279, 3182375355595501574, 279, 279, 279, 1471, 1471, 3582422224565948422, 1471, 3218202185753710598, 279, 3380111878854889478, 279, 3492798214715035654, 1471, 3600699948090486790, 1471, 3299459875305099270, 1471, 3425367228276871174, 279, 3600568324120293382, 363, 3708470023186313222, 1471, 363, 363, 3483668050429235206, 1471] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_8_0_4_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.l T5_4.r.r suffix806 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.l T5_4.r.r ([0, 279, 279, 279, 279, 279, 279, 279, 279, 1471, 1471, 279, 279, 279, 279, 279, 279, 1471, 687, 1471, 1471, 279, 279, 279, 279, 363, 1471, 1471, 1471, 363, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_8_0_4_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.r T5_4.r.l suffix839 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.l.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.r T5_4.r.l ([3609478749532377094] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_8_0_4_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.r T5_4.r.r suffix840 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_4.r.r.v) T1_8.r.r T2_7.r.r T3_8.r.r T4_0.l.r T5_4.r.r ([0, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 279, 1471, 279, 1, 4607936678301221118, 279, 279, 279, 279, 1471, 1471, 4490940067814842374, 1471, 279, 279, 279, 279] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_8_0_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.l.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.r T4_0.l T5_4.r suffix523 = some suffix872 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_7.r T3_8.r T4_0.l T5_4.r suffix524 = some suffix872
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix525)
            · exact ok_root_8_0_4_b29_b0
            · exact ok_root_8_0_4_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix559)
            · exact ok_root_8_0_4_b29_b2
            · exact ok_root_8_0_4_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix561)
            · exact ok_root_8_0_4_b29_b4
            · exact ok_root_8_0_4_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
            · exact ok_root_8_0_4_b29_b6
            · exact ok_root_8_0_4_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
            · exact ok_root_8_0_4_b29_b8
            · exact ok_root_8_0_4_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
            · exact ok_root_8_0_4_b29_b10
            · exact ok_root_8_0_4_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
            · exact ok_root_8_0_4_b29_b12
            · exact ok_root_8_0_4_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
            · exact ok_root_8_0_4_b29_b14
            · exact ok_root_8_0_4_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_8_0_4_b29_b16
            · exact ok_root_8_0_4_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix700)
            · exact ok_root_8_0_4_b29_b18
            · exact ok_root_8_0_4_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix702)
            · exact ok_root_8_0_4_b29_b20
            · exact ok_root_8_0_4_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
            · exact ok_root_8_0_4_b29_b22
            · exact ok_root_8_0_4_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix773)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
            · exact ok_root_8_0_4_b29_b24
            · exact ok_root_8_0_4_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
            · exact ok_root_8_0_4_b29_b26
            · exact ok_root_8_0_4_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
            · exact ok_root_8_0_4_b29_b28
            · exact ok_root_8_0_4_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_8_0_4_b29_b30
            · exact ok_root_8_0_4_b29_b31

theorem ok_root_8_0_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.r T4_0.r T5_4.l suffix872 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.l.v) T1_8.r T2_7.r T3_8.r T4_0.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_8_0_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.r T4_0.r T5_4.r suffix872 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_7.r.v).add T3_8.r.v).add T4_0.r.v).add T5_4.r.v) T1_8.r T2_7.r T3_8.r T4_0.r T5_4.r ([4454744364331556870] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_8_0_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_7.v).add T3_8.v).add T4_0.v).add T5_4.v) T1_8 T2_7 T3_8 T4_0 T5_4 suffix289 = some suffix873 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_8 T2_7 T3_8 T4_0 T5_4 suffix290 = some suffix873
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix298)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix291)
            · exact ok_root_8_0_4_b0
            · exact ok_root_8_0_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix298)
            · exact ok_root_8_0_4_b2
            · exact ok_root_8_0_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix299)
            · exact ok_root_8_0_4_b4
            · exact ok_root_8_0_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
            · exact ok_root_8_0_4_b6
            · exact ok_root_8_0_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
            · exact ok_root_8_0_4_b8
            · exact ok_root_8_0_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
            · exact ok_root_8_0_4_b10
            · exact ok_root_8_0_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_8_0_4_b12
            · exact ok_root_8_0_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix364)
            · exact ok_root_8_0_4_b14
            · exact ok_root_8_0_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix366)
            · exact ok_root_8_0_4_b16
            · exact ok_root_8_0_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix375)
            · exact ok_root_8_0_4_b18
            · exact ok_root_8_0_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix376)
            · exact ok_root_8_0_4_b20
            · exact ok_root_8_0_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
            · exact ok_root_8_0_4_b22
            · exact ok_root_8_0_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
            · exact ok_root_8_0_4_b24
            · exact ok_root_8_0_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
            · exact ok_root_8_0_4_b26
            · exact ok_root_8_0_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix523)
            · exact ok_root_8_0_4_b28
            · exact ok_root_8_0_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
            · exact ok_root_8_0_4_b30
            · exact ok_root_8_0_4_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_07
