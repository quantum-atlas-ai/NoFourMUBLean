import MUB6Joint.FirstArithmetic.Parts.Slab08_04.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_8.v).add T2_4.v).add v.v) T1_8 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([5547348028964814, 5842360558206358, 1022321822009073438, 1094669935826697526, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_4.v).add T3_1.v).add v.v) T1_8 T2_4 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix6 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix6 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([2624549325639784234, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

noncomputable def run_root_1_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_1.v).add T4_9.v).add v.v) T1_8 T2_4 T3_1 T4_9 v

theorem ok_root_1_9_0 : run_root_1_9 T5_0 suffix9 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_1_9_1 : run_root_1_9 T5_1 suffix9 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_9 T5_1 ([0, 2417592980912651146] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_1_9_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.l T3_1.l T4_9.l T5_2.l suffix12 = some suffix12 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.l T3_1.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12
  | decide +kernel

theorem ok_root_1_9_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.l T3_1.l T4_9.l T5_2.r suffix12 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.l T3_1.l T4_9.l T5_2.r ([1071852742141306370] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_1_9_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.l T3_1.l T4_9.r T5_2.l suffix13 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.l T3_1.l T4_9.r T5_2.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_1_9_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.l T3_1.l T4_9.r T5_2.r suffix14 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.l T3_1.l T4_9.r T5_2.r ([1035454087965255706] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

theorem ok_root_1_9_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.l T3_1.r T4_9.l T5_2.l suffix15 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.l T3_1.r T4_9.l T5_2.l ([0, 9, 1941048002630751842] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_1_9_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.l T3_1.r T4_9.l T5_2.r suffix18 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.l T3_1.r T4_9.l T5_2.r ([0, 2058141669975598170, 9, 9, 1823954665747559682, 1661825491638715006] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1_9_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.l T3_1.r T4_9.r T5_2.l suffix24 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.l T3_1.r T4_9.r T5_2.l ([0, 2130198550868780706, 1652816672946612370, 2076155252575082594, 1914025889261156242, 1967919112715258082, 2454255096537744994] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_1_9_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.l T3_1.r T4_9.r T5_2.r suffix31 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.l T3_1.r T4_9.r T5_2.r ([0, 1787924781737912010, 1616788202081731954, 2040126798772651394, 1959062288923009918, 2067147872182232818, 1950054479271847234, 1391608074989938626, 909723121213105722, 1490238485202725170, 918254944332114066, 0, 2130198723015038690, 2103177211200566834, 2112184032305432466, 2058140879760328442, 2229278103770478170, 2229278215490033018, 2211263438801327874, 2211263507546089018, 2499370257573258698, 2553537045180732746, 1, 2571551117121979890, 2688644707517629618, 1968069265337268074, 1887004575207757522, 1896011387689162802, 1778917848975968194, 2067148663272560354, 2031119995186550290, 2013105201280260002, 2039, 9, 9, 2292319023998662450, 2301282242905867866, 2436443566621930946, 2508501246718620794, 2418428832954291842, 2499493626398061890, 0, 2076155725181101346, 1, 2004097735813645834, 1905018647158228018, 2265307175793357850, 1, 2039, 2310343043000852926, 2607395076088300626, 2949853460303356486, 1, 1778918338895599058, 1589767433920410634, 2039, 218733883997270282, 1986084209492137138, 1914027045177569798, 2039, 2039, 9, 9, 2346203890180277442, 2481021634155159766, 2670630979618124318, 1, 2742687963670561390, 2993654717845946374, 0, 13, 2030978303692195842, 13, 2193248739417950170, 2184241531523155778, 13, 2174943957658585218, 13, 13, 2661306329730786818, 13, 1832960666291644698, 1661806279675808002, 13, 1670417654266923554, 1959061696275425426, 2039, 1913946285721282970, 1769725544328227266, 13, 2264822436863797162, 13, 2391257477981382522, 2463174334539613866, 13, 2408726518204229666, 0, 1949834345503975282, 1778530433712743978, 1940387341061794034, 2039, 2256237449278943862, 2165716855701497882, 5, 2561866498090010122, 2913279210386719826, 3574688256613486598, 2840737830612403810, 2039, 386874168541730906, 1327853811240905394, 5, 2039, 2039, 2039, 2039, 2282528972126373578, 2353764131442865298, 2219016781864528026, 2039, 3289836181461659694, 2087, 2748683636831155858, 2481347063289685018, 2624785613762822150, 2489624186048341722, 2705132863249159086] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_1_9_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.r T3_1.l T4_9.l T5_2.l suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.r T3_1.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_1_9_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.r T3_1.l T4_9.l T5_2.r suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.r T3_1.l T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_1_9_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_1.l T4_9.r T5_2.l suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_1.l T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_1_9_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_1.l T4_9.r T5_2.r suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_1.l T4_9.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_1_9_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.r T3_1.r T4_9.l T5_2.l suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.l T2_4.r T3_1.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_1_9_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.r T3_1.r T4_9.l T5_2.r suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.l T2_4.r T3_1.r T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_1_9_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_1.r T4_9.r T5_2.l suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.l T2_4.r T3_1.r T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_1_9_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_1.r T4_9.r T5_2.r suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.l T2_4.r T3_1.r T4_9.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_1_9_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_1.l T4_9.l T5_2.l suffix158 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_1.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_1_9_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.l T3_1.l T4_9.l T5_2.r suffix158 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.l T3_1.l T4_9.l T5_2.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_1_9_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.l T3_1.l T4_9.r T5_2.l suffix159 = some suffix160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.l T3_1.l T4_9.r T5_2.l ([1273476365539634002] ++ tail) = some tail from by
      intro tail
      rfl) suffix160
  | decide +kernel

theorem ok_root_1_9_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.l T3_1.l T4_9.r T5_2.r suffix160 = some suffix161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.l T3_1.l T4_9.r T5_2.r ([7626478885997410] ++ tail) = some tail from by
      intro tail
      rfl) suffix161
  | decide +kernel

theorem ok_root_1_9_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_1.r T4_9.l T5_2.l suffix161 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.l T3_1.r T4_9.l T5_2.l ([1724409444650981362] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_1_9_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.l T3_1.r T4_9.l T5_2.r suffix162 = some suffix172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.l T3_1.r T4_9.l T5_2.r ([0, 9, 9, 1499695785112098306, 1161636255239672662, 9, 9, 1516883943431870394, 1052446710422459890, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix172
  | decide +kernel

theorem ok_root_1_9_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.l T3_1.r T4_9.r T5_2.l suffix172 = some suffix187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.l T3_1.r T4_9.r T5_2.l ([0, 1301536048392411618, 1445149712626141906, 1887004291806525818, 1634802910276016338, 1940879923083065994, 1598711904540330634, 2391169517826414482, 2408533004685625634, 945637638293953450, 945258950566976774, 1499255670954793498, 1080859640855690534, 2327609499570936122, 2345249513818438410] ++ tail) = some tail from by
      intro tail
      rfl) suffix187
  | decide +kernel

theorem ok_root_1_9_2_b23_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_1.r.l T4_9.r.l T5_2.r.l suffix188 = some suffix189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_1.r.l T4_9.r.l T5_2.r.l ([729579024859208058] ++ tail) = some tail from by
      intro tail
      rfl) suffix189
  | decide +kernel

theorem ok_root_1_9_2_b23_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_1.r.l T4_9.r.l T5_2.r.r suffix189 = some suffix190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_1.r.l T4_9.r.l T5_2.r.r ([8317736725391426] ++ tail) = some tail from by
      intro tail
      rfl) suffix190
  | decide +kernel

theorem ok_root_1_9_2_b23_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_1.r.l T4_9.r.r T5_2.r.l suffix190 = some suffix191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_1.r.l T4_9.r.r T5_2.r.l ([846083001423792938] ++ tail) = some tail from by
      intro tail
      rfl) suffix191
  | decide +kernel

theorem ok_root_1_9_2_b23_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_1.r.l T4_9.r.r T5_2.r.r suffix191 = some suffix192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_1.r.l T4_9.r.r T5_2.r.r ([7565292035820298] ++ tail) = some tail from by
      intro tail
      rfl) suffix192
  | decide +kernel

theorem ok_root_1_9_2_b23_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_1.r.r T4_9.r.l T5_2.r.l suffix192 = some suffix223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_1.r.r T4_9.r.l T5_2.r.l ([0, 9, 1625795977326098306, 1661824370341574890, 1418630076480428210, 1887004841461774202, 1787925817280788162, 1778918201112516698, 2047, 9, 9, 2103176747520104410, 2022111894349616922, 2292328524683761226, 2337364632861463810, 2238284993997166370, 2079, 9, 9, 1391608590351481274, 963766780563053034, 1697853850469365786, 1499695707567691666, 1517709637557016866, 2047, 1877996912322787490, 9, 9, 9, 2031119591660656618, 2079] ++ tail) = some tail from by
      intro tail
      rfl) suffix223
  | decide +kernel

theorem ok_root_1_9_2_b23_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_1.r.r T4_9.r.l T5_2.r.r suffix223 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_1.r.r T4_9.r.l T5_2.r.r ([0, 1382601825291097770, 873695540247360746, 2079, 8485356028151642, 1607782150240015730, 1238443765279298174, 2039, 2039, 9, 9, 2079, 1822445977645155086, 2436277012756009654, 2597545432587333638, 2079, 2083, 9, 269607075829962434, 2079, 21, 1202247567295911578, 629737472259118218, 2047, 2083, 9, 2079, 1060001927265338786, 2156561821585298438, 2236488611753890182, 2079, 2079] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_1_9_2_b23_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_1.r.r T4_9.r.r T5_2.r.l suffix255 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.l T3_1.r.r T4_9.r.r T5_2.r.l ([0, 1535723254152505850, 1166428076168727130, 1481503964613053178, 1080542860163296218, 1661824309906061682, 2047, 1544730384226699962, 2043, 2057867960350107866, 1958586458467428514, 13, 1904147438246054378, 2175207841316460610, 2079, 2129802408670808402, 2087, 1175435490184002314, 486384807451831342, 963765946597829766, 17878066166255342, 1319550978802555506, 2047, 1107881460914899974, 2087, 1760735938235808218, 1454218484867353130, 1724346500946324170, 1381650716751268802, 1887003991025072450, 2079, 1796632793377467026, 2079] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

theorem ok_root_1_9_2_b23_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_1.r.r T4_9.r.r T5_2.r.r suffix288 = some suffix321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.l T3_1.r.r T4_9.r.r T5_2.r.r ([0, 2083, 2083, 35259145484430926, 132312662351543662, 2039, 2039, 2043, 2091, 2083, 776234356795503814, 1660200992205900434, 1658421221454248466, 2079, 2083, 2087, 2083, 6136880645741486, 21, 7214224357666406, 21, 2047, 2083, 2087, 230025946529267070, 511950214557444978, 635014499631241770, 294721899827167046, 1139637464567118802, 2079, 2079, 2079, 2083] ++ tail) = some tail from by
      intro tail
      rfl) suffix321
  | decide +kernel

theorem ok_root_1_9_2_b23_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_1.r.l T4_9.r.l T5_2.r.l suffix321 = some suffix322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_1.r.l T4_9.r.l T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix322
  | decide +kernel

theorem ok_root_1_9_2_b23_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_1.r.l T4_9.r.l T5_2.r.r suffix322 = some suffix323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_1.r.l T4_9.r.l T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix323
  | decide +kernel

theorem ok_root_1_9_2_b23_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_1.r.l T4_9.r.r T5_2.r.l suffix323 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_1.r.l T4_9.r.r T5_2.r.l ([1993564122387687842] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_1_9_2_b23_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_1.r.l T4_9.r.r T5_2.r.r suffix324 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_1.r.l T4_9.r.r T5_2.r.r ([1613792806683646250] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_1_9_2_b23_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_1.r.r T4_9.r.l T5_2.r.l suffix325 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_1.r.r T4_9.r.l T5_2.r.l ([0, 9, 9, 9, 9, 2751615817547969994, 3021629485336056830, 9, 9, 9, 9, 2643608617374496338, 2859209954291135690, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

theorem ok_root_1_9_2_b23_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_1.r.r T4_9.r.l T5_2.r.r suffix340 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_1.r.r T4_9.r.l T5_2.r.r ([0, 9, 9, 9, 3493641452147581166, 3627053190117523462, 9, 9, 9, 9, 3218104598436004478, 3625624787325911046, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_1_9_2_b23_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_1.r.r T4_9.r.r T5_2.r.l suffix354 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.l T2_4.l.r T3_1.r.r T4_9.r.r T5_2.r.l ([0, 2588606621200082738, 13, 2661148000345376530, 2876951346644837882, 13, 2750459130373343154, 3380919098314384586, 13, 2354727303915989114, 2399297107427624986, 2272822483342207394, 2526066400004380610, 2079, 2426635363982805242, 2079, 3003008155829675674, 3461676028627961122, 3218129804404746018] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_1_9_2_b23_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_1.r.r T4_9.r.r T5_2.r.r suffix373 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.l T2_4.l.r T3_1.r.r T4_9.r.r T5_2.r.r ([0, 2822068124283913706, 3360358814984434446, 2668461951154096170, 5, 3528922159708062486, 3967774173379424510, 3271548476860012154, 3206850716509402658, 4302951957391950206, 3987233789745419410, 2578029320021206810, 2639115809841534562, 2307144838249192010, 2377907073556789506, 2079, 2079, 2079, 2083, 4607917253041504654, 3679447624067625966, 4300977405633230138, 3314656027944203866] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_1_9_2_b23_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_1.r.l T4_9.r.l T5_2.r.l suffix396 = some suffix397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_1.r.l T4_9.r.l T5_2.r.l ([458545818212244322] ++ tail) = some tail from by
      intro tail
      rfl) suffix397
  | decide +kernel

theorem ok_root_1_9_2_b23_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_1.r.l T4_9.r.l T5_2.r.r suffix397 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_1.r.l T4_9.r.l T5_2.r.r ([6836801802529402] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_1_9_2_b23_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_1.r.l T4_9.r.r T5_2.r.l suffix398 = some suffix399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_1.r.l T4_9.r.r T5_2.r.l ([7855288788282958] ++ tail) = some tail from by
      intro tail
      rfl) suffix399
  | decide +kernel

theorem ok_root_1_9_2_b23_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_1.r.l T4_9.r.r T5_2.r.r suffix399 = some suffix400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_1.r.l T4_9.r.r T5_2.r.r ([6115263756299422] ++ tail) = some tail from by
      intro tail
      rfl) suffix400
  | decide +kernel

theorem ok_root_1_9_2_b23_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_1.r.r T4_9.r.l T5_2.r.l suffix400 = some suffix426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_1.r.r T4_9.r.l T5_2.r.l ([0, 9, 9, 1080860465288149674, 342270414489189266, 1589539078762666170, 1373173143480309866, 1229479532088572434, 747374959403211362, 9, 9, 9, 9, 1814850344690129090, 2079, 882491366301506426, 188550588466732158, 1327732921938745626, 1152540552990825122, 638708635916049210, 9, 9, 9, 9, 1724321466238900602, 1462484403073587586] ++ tail) = some tail from by
      intro tail
      rfl) suffix426
  | decide +kernel

theorem ok_root_1_9_2_b23_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_1.r.r T4_9.r.l T5_2.r.r suffix426 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_1.r.r T4_9.r.l T5_2.r.r ([0, 9, 9, 7857156637080450, 21, 1017011219690690546, 151455278464767698, 2079, 5906557835020802, 9, 9, 9, 9, 2079, 1468182273665852986, 21, 21, 917365203715234050, 447804696963766434, 7005314021268442, 21, 9, 9, 9, 9, 870588298937162138, 1504211044382287970] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_1_9_2_b23_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_1.r.r T4_9.r.r T5_2.r.l suffix453 = some suffix483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.l T3_1.r.r T4_9.r.r T5_2.r.l ([0, 747593791963765838, 8555337645686182, 1, 7992386975952606, 918730912689470386, 2079, 558442632818122158, 8027974806367966, 1337555903222160218, 522017343070190894, 1283064106358951014, 404198074041093966, 1526716252922657418, 2079, 1283389561792060542, 2079, 1, 7839254706036222, 441332159530147126, 7896867296345558, 7364651366534886, 846672554973207878, 7750431581601598, 1, 178166043948904446, 1220216881240087506, 1059117567589457918, 531420528855375734, 2115] ++ tail) = some tail from by
      intro tail
      rfl) suffix483
  | decide +kernel

theorem ok_root_1_9_2_b23_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_1.r.r T4_9.r.r T5_2.r.r suffix483 = some suffix515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.l T3_1.r.r T4_9.r.r T5_2.r.r ([0, 21, 21, 21, 21, 2079, 13976989265153134, 6256935781928582, 21, 6176561873063350, 869202491541175058, 32490098590523390, 21, 2079, 2079, 2079, 2091, 21, 21, 21, 6248806129216878, 21, 21, 21, 5214677699088006, 21, 31857913571057662, 21, 360629381432241654, 1522224986829081090, 401438274081701886, 1486195983199116042] ++ tail) = some tail from by
      intro tail
      rfl) suffix515
  | decide +kernel

theorem ok_root_1_9_2_b23_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_1.r.l T4_9.r.l T5_2.r.l suffix515 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_1.r.l T4_9.r.l T5_2.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_1_9_2_b23_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_1.r.l T4_9.r.l T5_2.r.r suffix516 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_1.r.l T4_9.r.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_1_9_2_b23_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_1.r.l T4_9.r.r T5_2.r.l suffix516 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_1.r.l T4_9.r.r T5_2.r.l ([1722424555573505134] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_1_9_2_b23_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_1.r.l T4_9.r.r T5_2.r.r suffix517 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_1.r.l T4_9.r.r T5_2.r.r ([1666337921527974698] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_1_9_2_b23_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_1.r.r T4_9.r.l T5_2.r.l suffix518 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_1.r.r T4_9.r.l T5_2.r.l ([0, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_1_9_2_b23_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_1.r.r T4_9.r.l T5_2.r.r suffix526 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.l.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_1.r.r T4_9.r.l T5_2.r.r ([0, 9, 2954369102529340466, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_1_9_2_b23_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_1.r.r T4_9.r.r T5_2.r.l suffix533 = some suffix561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.l.v) T1_8.r.r T2_4.l.r T3_1.r.r T4_9.r.r T5_2.r.l ([0, 2174574522962729330, 2101773659442252194, 2066153879872481930, 1903131489917332378, 2354982391015594178, 2079, 2201428994485971498, 2079, 9, 2803385222486616394, 2993912995879302962, 3618756658304837026, 2813456748954323090, 3244544471972759618, 9, 9, 1768810751555021862, 1163652746111422382, 2129705841928968746, 2079, 1886124244267342862, 1621732019473821694, 17, 3020789458494052362, 3491785777167435538, 2750204044241086898, 3360340639066958466] ++ tail) = some tail from by
      intro tail
      rfl) suffix561
  | decide +kernel

theorem ok_root_1_9_2_b23_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_1.r.r T4_9.r.r T5_2.r.r suffix561 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_9.r.r.v).add T5_2.r.r.v) T1_8.r.r T2_4.l.r T3_1.r.r T4_9.r.r T5_2.r.r ([0, 9, 2260814188097132602, 1738394926531132598, 2098684523657468362, 2079, 2079, 2079, 2095, 9, 17, 3904626884824769666, 17, 3341676956230162330, 17, 9, 9, 17, 17, 2079, 17, 1004308544963030486, 17, 17, 9, 9, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_1_9_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.l T3_1.r T4_9.r T5_2.r suffix187 = some suffix589 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_8.r T2_4.l T3_1.r T4_9.r T5_2.r suffix188 = some suffix589
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix396)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix321)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix192)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix190)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix189)
            · exact ok_root_1_9_2_b23_b0
            · exact ok_root_1_9_2_b23_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix191)
            · exact ok_root_1_9_2_b23_b2
            · exact ok_root_1_9_2_b23_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix255)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix223)
            · exact ok_root_1_9_2_b23_b4
            · exact ok_root_1_9_2_b23_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix288)
            · exact ok_root_1_9_2_b23_b6
            · exact ok_root_1_9_2_b23_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix325)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix323)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix322)
            · exact ok_root_1_9_2_b23_b8
            · exact ok_root_1_9_2_b23_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix324)
            · exact ok_root_1_9_2_b23_b10
            · exact ok_root_1_9_2_b23_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix354)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix340)
            · exact ok_root_1_9_2_b23_b12
            · exact ok_root_1_9_2_b23_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix373)
            · exact ok_root_1_9_2_b23_b14
            · exact ok_root_1_9_2_b23_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix515)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix400)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix398)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix397)
            · exact ok_root_1_9_2_b23_b16
            · exact ok_root_1_9_2_b23_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix399)
            · exact ok_root_1_9_2_b23_b18
            · exact ok_root_1_9_2_b23_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix453)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix426)
            · exact ok_root_1_9_2_b23_b20
            · exact ok_root_1_9_2_b23_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix483)
            · exact ok_root_1_9_2_b23_b22
            · exact ok_root_1_9_2_b23_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix518)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix516)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix516)
            · exact ok_root_1_9_2_b23_b24
            · exact ok_root_1_9_2_b23_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix517)
            · exact ok_root_1_9_2_b23_b26
            · exact ok_root_1_9_2_b23_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix526)
            · exact ok_root_1_9_2_b23_b28
            · exact ok_root_1_9_2_b23_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix561)
            · exact ok_root_1_9_2_b23_b30
            · exact ok_root_1_9_2_b23_b31

theorem ok_root_1_9_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.r T3_1.l T4_9.l T5_2.l suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.r T3_1.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_1_9_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.r T3_1.l T4_9.l T5_2.r suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.l.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.r T3_1.l T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_1_9_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.r T3_1.l T4_9.r T5_2.l suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.r T3_1.l T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_1_9_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.r T3_1.l T4_9.r T5_2.r suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.l.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.r T3_1.l T4_9.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_1_9_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.r T3_1.r T4_9.l T5_2.l suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.l.v) T1_8.r T2_4.r T3_1.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_1_9_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.r T3_1.r T4_9.l T5_2.r suffix589 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.r.v).add T4_9.l.v).add T5_2.r.v) T1_8.r T2_4.r T3_1.r T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_1_9_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.r T3_1.r T4_9.r T5_2.l suffix589 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.l.v) T1_8.r T2_4.r T3_1.r T4_9.r T5_2.l ([2975049774016301402] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_1_9_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.r T3_1.r T4_9.r T5_2.r suffix590 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_4.r.v).add T3_1.r.v).add T4_9.r.v).add T5_2.r.v) T1_8.r T2_4.r T3_1.r T4_9.r T5_2.r ([0, 3235906708599785234, 3868597473320187042, 9, 9, 3815283366218131770, 3224583915724171202] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_1_9_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_1.v).add T4_9.v).add T5_2.v) T1_8 T2_4 T3_1 T4_9 T5_2 suffix11 = some suffix597 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_4 T3_1 T4_9 T5_2 suffix12 = some suffix597
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix15)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix13)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix12)
            · exact ok_root_1_9_2_b0
            · exact ok_root_1_9_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix14)
            · exact ok_root_1_9_2_b2
            · exact ok_root_1_9_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix24)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix18)
            · exact ok_root_1_9_2_b4
            · exact ok_root_1_9_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix31)
            · exact ok_root_1_9_2_b6
            · exact ok_root_1_9_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
            · exact ok_root_1_9_2_b8
            · exact ok_root_1_9_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
            · exact ok_root_1_9_2_b10
            · exact ok_root_1_9_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
            · exact ok_root_1_9_2_b12
            · exact ok_root_1_9_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
            · exact ok_root_1_9_2_b14
            · exact ok_root_1_9_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix589)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix161)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix159)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix158)
            · exact ok_root_1_9_2_b16
            · exact ok_root_1_9_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix160)
            · exact ok_root_1_9_2_b18
            · exact ok_root_1_9_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix172)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix162)
            · exact ok_root_1_9_2_b20
            · exact ok_root_1_9_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix187)
            · exact ok_root_1_9_2_b22
            · exact ok_root_1_9_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix589)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix589)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix589)
            · exact ok_root_1_9_2_b24
            · exact ok_root_1_9_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix589)
            · exact ok_root_1_9_2_b26
            · exact ok_root_1_9_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix589)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix589)
            · exact ok_root_1_9_2_b28
            · exact ok_root_1_9_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix590)
            · exact ok_root_1_9_2_b30
            · exact ok_root_1_9_2_b31


end MUB6Joint.Seed0Native.Slab08_04
