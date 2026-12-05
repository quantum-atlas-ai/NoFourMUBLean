import MUB6Joint.FirstArithmetic.Parts.Slab08_10.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_8.v).add T2_10.v).add v.v) T1_8 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 216169964857298246, 8011215257774658, 8204222271630406, 612486623862504086, 3281823417682106898, 2381326689349016258, 2425874501794057002] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix8 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([7576461228476722, 2260815522462879510, 2314858393775159906, 969491972606674186, 60917333632925894, 2197923740557749878, 2567060444930112402, 2460332544122427226, 2236085026452148886, 0, 0, 0, 2876281482521874926, 5, 3146822134039319094, 2551837913646109198, 2209977436224598022, 5, 2840454514790634070, 0, 2750905022262726662, 2210473419316506718, 0, 0, 3353819602743203754, 3736633443727972794, 5, 3389752038010131962, 3583054763077409026, 3745421264651557010, 5, 5, 5, 0, 5, 3281806341995238426, 5, 3592237502800336514, 5, 5, 9, 9, 9, 5, 3637106454458013778, 5, 3245399543767898362, 0, 3381416851509900078, 3700762633163937682, 2975658546957391562, 3344821181936048506, 0, 2913025095646286430, 3354069265728238882, 2759734611509069050, 2534837938932421858, 2939818342204053298, 2499484745076028914, 9, 9, 9, 9, 1480783682889004970, 1967532489754403630, 0, 3425629639539627970, 3317922124491921690, 2876924958583011482, 3547297197861477074, 13, 9, 2722972345835723282, 2101984929126144490, 3191020281162374246, 2533811360095095578, 2624428710427150058, 0, 5, 5, 0, 5, 2633854737119713826, 5, 3048149799334321190, 5, 5, 1867944047260211994, 5, 2300117267360259350, 5, 5, 2165919167956474282, 0, 0, 3754481273955949442, 3610128862203091682, 0, 3916856369554136190, 3434390547711707650, 3556357559805811742, 2804414365196843938, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_10.v).add T3_2.v).add v.v) T1_8 T2_10 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix111 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix111 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix111 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix111 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix111 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix111 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix111 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix111 = some suffix116 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([2883279401999502542, 2783232650881665978, 2486452826448860954, 2181777785033945486, 2218448073394814982] ++ tail) = some tail from by
      intro tail
      rfl) suffix116
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix116 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([0, 0, 3146206991341327206, 3101540233557667846, 2632674266335973382, 1, 3019851355662586774, 2930263011078082566, 1, 2705118385645032078, 0, 1, 2543155263168774150, 2156091573318828038, 1, 1, 2228132494812377094, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_10.v).add T3_2.v).add T4_9.v).add v.v) T1_8 T2_10 T3_2 T4_9 v

theorem ok_root_2_9_0 : run_root_2_9 T5_0 suffix134 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_2_9_1 : run_root_2_9 T5_1 suffix134 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_2_9_2 : run_root_2_9 T5_2 suffix134 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_2_9_3 : run_root_2_9 T5_3 suffix134 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_2_9_4 : run_root_2_9 T5_4 suffix135 = some suffix191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_4 ([0, 5, 3529284925754708742, 3871285045138298570, 5, 3353503647118923954, 3244881322128184874, 0, 5, 3799474618549538822, 5, 4141325359247266630, 1, 4393052705019973638, 5, 5, 5, 5, 3655342885470998574, 3790063364986639230, 9, 9, 9, 3298397285189136390, 3779635614921159198, 5, 2623675248574207226, 5, 5, 3091707253883933014, 3343521276416234642, 0, 4582175968113726986, 5, 3618908033414862826, 4050918727661656498, 4068907880307234242, 3725692303151871898, 3253562645084641450, 3644882716169607802, 3644795854742623962, 4130414526971517194, 3483572532538576902, 4149146099606623118, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 3119053641051280302, 4608365108052563630] ++ tail) = some tail from by
      intro tail
      rfl) suffix191
  | decide +kernel

theorem ok_root_2_9_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_8.l T2_10.l T3_2.l T4_9.l T5_5.l suffix192 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_8.l T2_10.l T3_2.l T4_9.l T5_5.l ([0, 1, 1, 4313582637195186182, 3728299025340768262, 1, 1, 3620478368027545606, 4034641780870746806, 3792027200074461374, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

theorem ok_root_2_9_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_8.l T2_10.l T3_2.l T4_9.l T5_5.r suffix204 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_8.l T2_10.l T3_2.l T4_9.l T5_5.r ([2777750224974839814] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_2_9_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_8.l T2_10.l T3_2.l T4_9.r T5_5.l suffix205 = some suffix216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_8.l T2_10.l T3_2.l T4_9.r T5_5.l ([0, 4394202626285241278, 13, 4051947230333337606, 4430729072158446962, 4052830653607040058, 4520382579987691570, 3772864206472685426, 4610535244738212382, 4439921186324422662, 4610652655824151470] ++ tail) = some tail from by
      intro tail
      rfl) suffix216
  | decide +kernel

theorem ok_root_2_9_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_8.l T2_10.l T3_2.l T4_9.r T5_5.r suffix216 = some suffix217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_8.l T2_10.l T3_2.l T4_9.r T5_5.r ([3345360892373008886] ++ tail) = some tail from by
      intro tail
      rfl) suffix217
  | decide +kernel

theorem ok_root_2_9_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_8.l T2_10.l T3_2.r T4_9.l T5_5.l suffix217 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_8.l T2_10.l T3_2.r T4_9.l T5_5.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_2_9_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_8.l T2_10.l T3_2.r T4_9.l T5_5.r suffix218 = some suffix219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_8.l T2_10.l T3_2.r T4_9.l T5_5.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix219
  | decide +kernel

theorem ok_root_2_9_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_8.l T2_10.l T3_2.r T4_9.r T5_5.l suffix219 = some suffix220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_8.l T2_10.l T3_2.r T4_9.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix220
  | decide +kernel

theorem ok_root_2_9_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_8.l T2_10.l T3_2.r T4_9.r T5_5.r suffix220 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_8.l T2_10.l T3_2.r T4_9.r T5_5.r ([4610306093970162182] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_2_9_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_8.l T2_10.r T3_2.l T4_9.l T5_5.l suffix221 = some suffix223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_8.l T2_10.r T3_2.l T4_9.l T5_5.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix223
  | decide +kernel

theorem ok_root_2_9_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_8.l T2_10.r T3_2.l T4_9.l T5_5.r suffix223 = some suffix223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_8.l T2_10.r T3_2.l T4_9.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix223
  | decide +kernel

theorem ok_root_2_9_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_8.l T2_10.r T3_2.l T4_9.r T5_5.l suffix223 = some suffix232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_8.l T2_10.r T3_2.l T4_9.r T5_5.l ([0, 5, 3782818016274683634, 3989095283773413802, 4341263338957822346, 5, 4503596846010438286, 4610610070718281618, 4611181167881516586] ++ tail) = some tail from by
      intro tail
      rfl) suffix232
  | decide +kernel

theorem ok_root_2_9_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_8.l T2_10.r T3_2.l T4_9.r T5_5.r suffix232 = some suffix236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_8.l T2_10.r T3_2.l T4_9.r T5_5.r ([0, 3485341915104569530, 3783020424319386238, 4323451447105381674] ++ tail) = some tail from by
      intro tail
      rfl) suffix236
  | decide +kernel

theorem ok_root_2_9_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_8.l T2_10.r T3_2.r T4_9.l T5_5.l suffix236 = some suffix236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_8.l T2_10.r T3_2.r T4_9.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix236
  | decide +kernel

theorem ok_root_2_9_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_8.l T2_10.r T3_2.r T4_9.l T5_5.r suffix236 = some suffix236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_8.l T2_10.r T3_2.r T4_9.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix236
  | decide +kernel

theorem ok_root_2_9_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_8.l T2_10.r T3_2.r T4_9.r T5_5.l suffix236 = some suffix237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_8.l T2_10.r T3_2.r T4_9.r T5_5.l ([4610909962665980438] ++ tail) = some tail from by
      intro tail
      rfl) suffix237
  | decide +kernel

theorem ok_root_2_9_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_8.l T2_10.r T3_2.r T4_9.r T5_5.r suffix237 = some suffix238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_10.r.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_8.l T2_10.r T3_2.r T4_9.r T5_5.r ([3755594952381435910] ++ tail) = some tail from by
      intro tail
      rfl) suffix238
  | decide +kernel

theorem ok_root_2_9_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_8.r T2_10.l T3_2.l T4_9.l T5_5.l suffix238 = some suffix301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_8.r T2_10.l T3_2.l T4_9.l T5_5.l ([0, 3182744896646971398, 1, 3889721205880352982, 3336213291157274630, 1, 1, 3673004083043196934, 1, 3102380045734260742, 2471989922774646790, 3426128435364238302, 3220070185822588974, 1, 1, 3835662002119233542, 3227904269451083782, 9, 9, 9, 9, 1, 1, 3406544398594875398, 2884724520443445254, 2128903701077922278, 1363814633744621662, 2686927215207126282, 2002960030005883758, 2641804193787035654, 1, 3325999391000686646, 0, 1, 1, 3307939774263877638, 1, 1, 1, 1, 1, 3075007084656840710, 2462868657363476486, 1, 1, 1, 1, 9, 9, 9, 9, 1, 1, 1, 1, 998193357849891086, 1, 1578470897265390634, 953006492260868910, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix301
  | decide +kernel

theorem ok_root_2_9_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_8.r T2_10.l T3_2.l T4_9.l T5_5.r suffix301 = some suffix318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_8.r T2_10.l T3_2.l T4_9.l T5_5.r ([0, 2741922522938892494, 1, 1, 2660568187945594886, 2355378601565561102, 1, 2795782593069801478, 2372769180852187142, 9, 1, 2488803173476392966, 2065824971501195270, 1116317551335326358, 1, 2074885939492413446, 1444772902262173702] ++ tail) = some tail from by
      intro tail
      rfl) suffix318
  | decide +kernel

theorem ok_root_2_9_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_8.r T2_10.l T3_2.l T4_9.r T5_5.l suffix318 = some suffix490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_8.r T2_10.l T3_2.l T4_9.r T5_5.l ([0, 4285570921165337642, 3452756790303638554, 3951811923927222170, 13, 4609303367810162750, 3880317992715960326, 4141068661268243254, 3799587884764239498, 3674308383492093074, 4402726135004141882, 3547358770278639642, 4609946225217712646, 0, 1, 1, 4610059391908454774, 4583388993612144822, 1, 1, 1, 4611234747691360414, 4449482834685288454, 4610759269176435286, 4611216008783454590, 1, 1, 4610350860526928102, 1, 4312628758367723526, 3925644173367877638, 4609408249927098702, 4141411708280263046, 1, 1, 4573178125762650118, 1, 4539010140326424582, 3989878204748447750, 4610385375881601646, 4611083638780436678, 1, 1, 4609884796974104742, 4412060201006759942, 4609329819728557586, 0, 21, 13, 4610332190606074822, 4610731734167151406, 13, 4610323651901366670, 4518896040437154702, 3852776711782421554, 13, 21, 4609153154179018902, 21, 4609760256377750642, 4213847533881246770, 4609231932518311442, 3889043002943465018, 4609453333250441822, 4609831002559881542, 4609399513058034438, 9, 9, 3707738132969711818, 3118487663433172946, 3842706883246228158, 3483157084791668870, 3842775787407516706, 3154852331372156858, 0, 9, 9, 9, 13, 9, 9, 9, 9, 9, 9, 9, 9, 2138023754733721690, 1418102157077247986, 2560657612085852682, 2020673681769269626, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3699224047423330938, 3100877885470087554, 3861240989976908750, 0, 3915291611330068486, 3352904032152727558, 4166837134384800366, 3492004957554594502, 1, 1, 4446061448475262982, 4014247639724044294, 3943765693974990854, 3048133337351127046, 3942880600218244098, 2199, 3961024142443585542, 3047452623236575238, 4608851356341506490, 2199, 9, 9, 9, 9, 9, 9, 9, 9, 2190911110298756222, 2199, 2199, 2199, 3333595087783673862, 2276607360100851770, 3707335737483526910, 2199, 4427818515726227306, 0, 4040401775212963122, 3388158283023979882, 3770150612838057770, 13, 4607653919478346198, 4607996176958795822, 4607240013530624990, 4265581755936469870, 4536277284743882306, 3686183109173741102, 4112626494732331114, 3370337398292015066, 4608345112418730686, 2199, 4607838765898450114, 4608233748338684782, 9, 9, 9, 9, 3481288374133507354, 9, 3440755062760461746, 2648711730214480274, 2199, 2882440968540187306, 2558691341700147738, 3571360916611958194, 2199, 3463274095748302722, 3472280492222326370] ++ tail) = some tail from by
      intro tail
      rfl) suffix490
  | decide +kernel

theorem ok_root_2_9_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_8.r T2_10.l T3_2.l T4_9.r T5_5.r suffix490 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_8.r T2_10.l T3_2.l T4_9.r T5_5.r ([0, 13, 3398845827826745350, 2939707071940358430, 13, 2787020091477066994, 13, 3381425508886913030, 2796335153422839878, 3637650664737629118, 2957730266022356106, 9, 2920883871919689734, 2380926467261976758, 3172592431546663902, 13, 1804962720561087914, 1273608306885912114, 2398729759419721874, 13, 0, 2785880997877018806, 2254667347710816998, 2893501195735061486, 2479442708640699658, 1, 1, 3672360649410342918, 3325917248584937566, 2229092948092944390, 1553438413824340694, 2199, 2101931988183139738, 1, 1, 2199, 3191671559961497606, 9, 9, 9, 9, 9, 1, 9, 9, 1012145842580059058, 196707655319942594, 2199, 835664064430643066, 1534225368186331142, 1623953706950619142, 2199, 1947640133909999782, 1706094814819807238, 0, 2947262916102141402, 13, 3888110617919082862, 3316602065756418790, 3680777909145613330, 13, 2763574105836992066, 2389617006450001698, 2893404438279301074, 13, 4019664985535197698, 3335240986601804438, 3870324917454377990, 3271777175396095226, 9, 13, 13, 9, 9, 3224959971523138866, 2820330896064558514, 1839034498552670378, 1524274967996324018, 2199058448177277338, 1929343847476787554, 2946238661864608590, 2379457520037893078, 3161997537854404018, 2613407205780198970, 2317814499407664314] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_2_9_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_8.r T2_10.l T3_2.r T4_9.l T5_5.l suffix575 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.l.v) T1_8.r T2_10.l T3_2.r T4_9.l T5_5.l ([0, 1, 1, 1, 1, 1, 1, 3325647692361932806, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_2_9_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_8.r T2_10.l T3_2.r T4_9.l T5_5.r suffix584 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.l.v).add T5_5.r.v) T1_8.r T2_10.l T3_2.r T4_9.l T5_5.r ([0, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_2_9_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_8.r T2_10.l T3_2.r T4_9.r T5_5.l suffix593 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.l.v) T1_8.r T2_10.l T3_2.r T4_9.r T5_5.l ([0, 1, 4321215261413875718, 1, 4609523668238835734, 1, 4202948046462193670, 0, 1, 1, 1, 1, 1, 1, 4347673925810020358, 1, 1, 1, 1, 4084780378985885702, 1, 1, 1, 1, 4148183381800280070, 3644509757867974662, 1, 1, 1, 1, 4607321459261395918, 0, 21, 4338071710838730758, 4608372152962769150, 4446646757109874694, 4608296458518638958, 1, 3850584058529546990, 4012713164305698998, 4102786221743612574, 4211004064763244550, 3850584195796018442, 4012713275764593462, 4085457883547787270, 4400023410213925046, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_2_9_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_8.r T2_10.l T3_2.r T4_9.r T5_5.r suffix640 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.l.v).add T3_2.r.v).add T4_9.r.v).add T5_5.r.v) T1_8.r T2_10.l T3_2.r T4_9.r T5_5.r ([0, 1, 1, 1, 3002697280507744262, 3916523054014783494, 3484625566302777350, 1, 1, 1, 1, 1, 5, 3564010676625395718, 5, 5, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3280188358003830790, 2947273425522446342, 1, 1, 1, 1, 2479884174969982982, 0, 4068238041070342150, 1, 4329010846068895950, 3870096519549940158, 1, 1, 4113767008992161798, 3852883252221636614, 4608634493911887926, 4203749893954597022, 1, 1, 4356521790167977990, 4158662147267227654, 3778974150610120718, 3315718900519268646, 3787717114886877766, 3378522686887031526, 1, 1, 3761276492504363198, 3716337665884770310, 3316004979625324550, 4165834851649302758, 3464214259435565614, 1, 1, 4184342814097264646, 3878563862923833350, 2902984199499288582, 1, 1, 1, 3037776615077875718] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_2_9_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_8.r T2_10.r T3_2.l T4_9.l T5_5.l suffix719 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.l.v) T1_8.r T2_10.r T3_2.l T4_9.l T5_5.l ([0, 5, 5, 2625165258020361554, 5, 3291848206249586694, 5, 5, 1633969166979438178, 2336061427661410702, 1750966966326112262, 2740944975016498418, 2228454003044257966, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_2_9_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_8.r T2_10.r T3_2.l T4_9.l T5_5.r suffix733 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.l.v).add T5_5.r.v) T1_8.r T2_10.r T3_2.l T4_9.l T5_5.r ([0, 2598425229161701382, 306242399213835626, 1337154061511114758, 351278549323964478] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_2_9_5_b26_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.l T3_2.l.l T4_9.r.l T5_5.l.l suffix739 = some suffix740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.l T3_2.l.l T4_9.r.l T5_5.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix740
  | decide +kernel

theorem ok_root_2_9_5_b26_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.l T3_2.l.l T4_9.r.l T5_5.l.r suffix740 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.l T3_2.l.l T4_9.r.l T5_5.l.r ([0, 5, 5, 5, 3391207209534609186, 5, 5, 17, 5, 1850975665734753366, 5, 2373394411595061242, 5, 2706660058296842490, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_2_9_5_b26_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.l T3_2.l.l T4_9.r.r T5_5.l.l suffix758 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.l T3_2.l.l T4_9.r.r T5_5.l.l ([3493220307529898498] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_2_9_5_b26_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.l T3_2.l.l T4_9.r.r T5_5.l.r suffix759 = some suffix760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.l T3_2.l.l T4_9.r.r T5_5.l.r ([3547944285573749298] ++ tail) = some tail from by
      intro tail
      rfl) suffix760
  | decide +kernel

theorem ok_root_2_9_5_b26_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.l T3_2.l.r T4_9.r.l T5_5.l.l suffix760 = some suffix761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.l T3_2.l.r T4_9.r.l T5_5.l.l ([3556315661980407370] ++ tail) = some tail from by
      intro tail
      rfl) suffix761
  | decide +kernel

theorem ok_root_2_9_5_b26_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.l T3_2.l.r T4_9.r.l T5_5.l.r suffix761 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.l T3_2.l.r T4_9.r.l T5_5.l.r ([0, 5, 3746992546020070262, 4611630820485444502, 4152315971246359502, 1, 1, 4610997922603098598, 4611358167112671494, 5, 5, 5, 4179338650746385254, 3566523801862673530, 3256100393323181066, 4016689743805814074, 3765006498406184082, 4530233047165292550, 1, 4610760754948903374, 4611314410400702542, 5, 5, 5, 3048882291326588778, 5, 3476777736436265870, 5, 3891108635748840414] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_2_9_5_b26_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.l T3_2.l.r T4_9.r.r T5_5.l.l suffix790 = some suffix791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.l T3_2.l.r T4_9.r.r T5_5.l.l ([3961375247260719170] ++ tail) = some tail from by
      intro tail
      rfl) suffix791
  | decide +kernel

theorem ok_root_2_9_5_b26_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.l T3_2.l.r T4_9.r.r T5_5.l.r suffix791 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.l T3_2.l.r T4_9.r.r T5_5.l.r ([0, 4611084921691157730, 4611585633093616722, 4610600616976721402, 4611030946800428450, 4610619278378894110, 4610944304181789294, 4610565642769351590, 5, 3927136264453265042, 5, 4404517124648703762, 5, 4611683802430763934, 21, 4611225916093654186, 4610865063002306074, 4584660475241592122, 4610138693956532098, 4358433312337446690, 4610228058879779702, 4610689303865549398, 4609743749887091922, 4610156594903155710, 5, 3476750111537633314, 5, 4125293939743947050, 5, 4476576140412326954, 4610575710195971626, 4611085333601031522] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_2_9_5_b26_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.r T3_2.l.l T4_9.r.l T5_5.l.l suffix823 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.r T3_2.l.l T4_9.r.l T5_5.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_2_9_5_b26_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.r T3_2.l.l T4_9.r.l T5_5.l.r suffix824 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.r T3_2.l.l T4_9.r.l T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_2_9_5_b26_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.r T3_2.l.l T4_9.r.r T5_5.l.l suffix825 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.r T3_2.l.l T4_9.r.r T5_5.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_2_9_5_b26_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.r T3_2.l.l T4_9.r.r T5_5.l.r suffix826 = some suffix827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.r T3_2.l.l T4_9.r.r T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix827
  | decide +kernel

theorem ok_root_2_9_5_b26_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.r T3_2.l.r T4_9.r.l T5_5.l.l suffix827 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.r T3_2.l.r T4_9.r.l T5_5.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_2_9_5_b26_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.r T3_2.l.r T4_9.r.l T5_5.l.r suffix828 = some suffix829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.r T3_2.l.r T4_9.r.l T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix829
  | decide +kernel

theorem ok_root_2_9_5_b26_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.r T3_2.l.r T4_9.r.r T5_5.l.l suffix829 = some suffix830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.l T2_10.r.r T3_2.l.r T4_9.r.r T5_5.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix830
  | decide +kernel

theorem ok_root_2_9_5_b26_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.r T3_2.l.r T4_9.r.r T5_5.l.r suffix830 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.l.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.l T2_10.r.r T3_2.l.r T4_9.r.r T5_5.l.r ([3408140784111720770] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_9_5_b26_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.l T3_2.l.l T4_9.r.l T5_5.l.l suffix831 = some suffix832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.l T3_2.l.l T4_9.r.l T5_5.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix832
  | decide +kernel

theorem ok_root_2_9_5_b26_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.l T3_2.l.l T4_9.r.l T5_5.l.r suffix832 = some suffix862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.l T3_2.l.l T4_9.r.l T5_5.l.r ([0, 5, 603101312443227454, 5, 774087839154446006, 5, 1274190871276821050, 2137874864244005586, 1544168633133964210, 5, 5, 5, 5, 5, 5, 5, 9, 9, 9, 9, 5, 43934426966531254, 1272480315327126718, 295726361052454478, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix862
  | decide +kernel

theorem ok_root_2_9_5_b26_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.l T3_2.l.l T4_9.r.r T5_5.l.l suffix862 = some suffix863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.l T3_2.l.l T4_9.r.r T5_5.l.l ([3037855711871638170] ++ tail) = some tail from by
      intro tail
      rfl) suffix863
  | decide +kernel

theorem ok_root_2_9_5_b26_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.l T3_2.l.l T4_9.r.r T5_5.l.r suffix863 = some suffix896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.l T3_2.l.l T4_9.r.r T5_5.l.r ([0, 1687425820173278870, 1070972712081776606, 1930214669516398590, 13, 2407782300331809862, 1832186636566273558, 2866637979550490390, 2317603393248619758, 5, 5, 5, 1336641821912186878, 5, 1787046919906794614, 5, 1985098973207076422, 9, 9, 1253945466010845182, 9, 1434125567443082846, 826569926445072094, 1730781918028799862, 1280896291480563526, 5, 5, 1, 790963551589482494, 5, 998297136095305222, 5, 1052031850236616678] ++ tail) = some tail from by
      intro tail
      rfl) suffix896
  | decide +kernel

theorem ok_root_2_9_5_b26_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.l T3_2.l.r T4_9.r.l T5_5.l.l suffix896 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.l T3_2.l.r T4_9.r.l T5_5.l.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel

theorem ok_root_2_9_5_b26_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.l T3_2.l.r T4_9.r.l T5_5.l.r suffix921 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.l T3_2.l.r T4_9.r.l T5_5.l.r ([0, 2642512037619439274, 2199, 2199, 2199, 3790948277386482038, 2629573062408589318, 2199, 2199, 5, 5, 5, 2210544464479394090, 5, 2751364310599996618, 5, 3039304085044991418, 1637791658361754778, 2203, 2203, 2199, 2596364388508111994, 1678623628646354950, 3365744927806853998, 2199, 5, 1133832834381781530, 5, 1372228636412746482, 5, 1759833753531717346, 5, 2199] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_2_9_5_b26_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.l T3_2.l.r T4_9.r.r T5_5.l.l suffix954 = some suffix955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.l T3_2.l.r T4_9.r.r T5_5.l.l ([3415727621701376282] ++ tail) = some tail from by
      intro tail
      rfl) suffix955
  | decide +kernel

theorem ok_root_2_9_5_b26_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.l T3_2.l.r T4_9.r.r T5_5.l.r suffix955 = some suffix988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.l.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.l T3_2.l.r T4_9.r.r T5_5.l.r ([0, 2203, 2199, 4383744690114009938, 2207, 2199, 2199, 2207, 2199, 5, 2203, 5, 2207, 5, 2199, 2207, 2207, 2203, 2199, 2585714283786960230, 2203, 2199, 2199, 4607342603150170370, 2199, 5, 2203, 5, 2203, 5, 2199, 2910938087984994962, 2203] ++ tail) = some tail from by
      intro tail
      rfl) suffix988
  | decide +kernel

theorem ok_root_2_9_5_b26_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.r T3_2.l.l T4_9.r.l T5_5.l.l suffix988 = some suffix989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.r T3_2.l.l T4_9.r.l T5_5.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix989
  | decide +kernel

theorem ok_root_2_9_5_b26_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.r T3_2.l.l T4_9.r.l T5_5.l.r suffix989 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.r T3_2.l.l T4_9.r.l T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_2_9_5_b26_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.r T3_2.l.l T4_9.r.r T5_5.l.l suffix990 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.r T3_2.l.l T4_9.r.r T5_5.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_2_9_5_b26_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.r T3_2.l.l T4_9.r.r T5_5.l.r suffix991 = some suffix992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.l.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.r T3_2.l.l T4_9.r.r T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix992
  | decide +kernel

theorem ok_root_2_9_5_b26_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.r T3_2.l.r T4_9.r.l T5_5.l.l suffix992 = some suffix993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.r T3_2.l.r T4_9.r.l T5_5.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix993
  | decide +kernel

theorem ok_root_2_9_5_b26_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.r T3_2.l.r T4_9.r.l T5_5.l.r suffix993 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.l.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.r T3_2.l.r T4_9.r.l T5_5.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_2_9_5_b26_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.r T3_2.l.r T4_9.r.r T5_5.l.l suffix994 = some suffix995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.l.v) T1_8.r.r T2_10.r.r T3_2.l.r T4_9.r.r T5_5.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix995
  | decide +kernel

theorem ok_root_2_9_5_b26_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.r T3_2.l.r T4_9.r.r T5_5.l.r suffix995 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_8.r.r.v).add T2_10.r.r.v).add T3_2.l.r.v).add T4_9.r.r.v).add T5_5.l.r.v) T1_8.r.r T2_10.r.r T3_2.l.r T4_9.r.r T5_5.l.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_2_9_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.l.v) T1_8.r T2_10.r T3_2.l T4_9.r T5_5.l suffix738 = some suffix1024 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_8.r T2_10.r T3_2.l T4_9.r T5_5.l suffix739 = some suffix1024
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix831)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix823)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix760)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix758)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix740)
            · exact ok_root_2_9_5_b26_b0
            · exact ok_root_2_9_5_b26_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix759)
            · exact ok_root_2_9_5_b26_b2
            · exact ok_root_2_9_5_b26_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix790)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix761)
            · exact ok_root_2_9_5_b26_b4
            · exact ok_root_2_9_5_b26_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix791)
            · exact ok_root_2_9_5_b26_b6
            · exact ok_root_2_9_5_b26_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix827)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix825)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix824)
            · exact ok_root_2_9_5_b26_b8
            · exact ok_root_2_9_5_b26_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix826)
            · exact ok_root_2_9_5_b26_b10
            · exact ok_root_2_9_5_b26_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix829)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix828)
            · exact ok_root_2_9_5_b26_b12
            · exact ok_root_2_9_5_b26_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix830)
            · exact ok_root_2_9_5_b26_b14
            · exact ok_root_2_9_5_b26_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix988)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix896)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix862)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix832)
            · exact ok_root_2_9_5_b26_b16
            · exact ok_root_2_9_5_b26_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix863)
            · exact ok_root_2_9_5_b26_b18
            · exact ok_root_2_9_5_b26_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix954)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix921)
            · exact ok_root_2_9_5_b26_b20
            · exact ok_root_2_9_5_b26_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix955)
            · exact ok_root_2_9_5_b26_b22
            · exact ok_root_2_9_5_b26_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix992)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix990)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix989)
            · exact ok_root_2_9_5_b26_b24
            · exact ok_root_2_9_5_b26_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix991)
            · exact ok_root_2_9_5_b26_b26
            · exact ok_root_2_9_5_b26_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix994)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix993)
            · exact ok_root_2_9_5_b26_b28
            · exact ok_root_2_9_5_b26_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix995)
            · exact ok_root_2_9_5_b26_b30
            · exact ok_root_2_9_5_b26_b31

theorem ok_root_2_9_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_8.r T2_10.r T3_2.l T4_9.r T5_5.r suffix1024 = some suffix1248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_10.r.v).add T3_2.l.v).add T4_9.r.v).add T5_5.r.v) T1_8.r T2_10.r T3_2.l T4_9.r T5_5.r ([0, 2499494029466269458, 2949299211001178530, 2309664918386821402, 0, 3719970011932705890, 1, 4485582368989503686, 4035222036952793566, 2796732758894093450, 3175034444727092514, 2679638073416869370, 1, 1, 4269409681842970646, 3638905261628195198, 2688646659609089930, 3130000135657796558, 3454258982327079978, 3057941794254185674, 2418429475787670198, 0, 4143307590826190034, 3656909708635588026, 4070633944065123874, 13, 4611339608484258294, 4458559693105390110, 4610916940878832470, 4485141031103263622, 3557840717111043802, 3945149584809437018, 3539825283414607842, 4206359432333321222, 4611630012135441506, 4206358448644007178, 3719968917332665818, 2976575894550021866, 3538795772376221546, 3020855426983446506, 4611277907457925454, 4215365047476355502, 4610635217318290262, 4007319666659681338, 3021912447860365362, 2607580874154576026, 3467767921803077914, 2958860777430944106, 3900114829881435266, 3409222023905969458, 4539625169246102762, 3882099181428434354, 2913587072468632970, 2733444126996438002, 2796733334552802890, 3409222110286059818, 2598573704683825322, 936745200532158618, 81060832693225586, 1904217807907371938, 1237685062537865842, 0, 1396113297598972934, 1229479762940659314, 2199, 1463666011791058818, 2199, 2364387401069183182, 2199, 2199, 1508704253626292330, 1724876606335474034, 1319552141623187874, 2382403018936603754, 1959064155756651770, 2733683463453824258, 2211, 207163207609181090, 8204172572551314, 2199, 8018626168637986, 1228698780066717702, 216065299750240262, 2199, 2199, 170774903321008818, 8556797326424706, 503688959763684306, 8529962613873642, 918584359051597274, 405322843540108842, 2199, 2211, 0, 981780439245555850, 1796933349788050078, 2112184451934999302, 1526716096616764698, 1778919277326018170, 8107088851314962, 8009597711788610, 8687871501308750, 8563571394327570, 8352344395339442, 8362432935783322, 8987874193786642, 36026505999616050, 8687784904943906, 0, 2199, 1967320978247895226, 2207, 2326865678510311770, 2199, 2199, 2199, 2207, 2207, 2211, 2207, 1850869502197476438, 2199, 2211, 2207, 2207, 2199, 376815837432196026, 2207, 1326406855259810698, 2199, 2199, 2199, 2207, 2203, 8406070326992334, 2207, 161175493336420350, 2199, 2211, 2207, 2207, 0, 1615943450122406202, 13, 2507876078223324354, 2003349774613706386, 2714263206950516378, 2309000813088085914, 1125896185179728698, 1508314455491021794, 1282949756135893978, 2211, 1589766980589062234, 2215, 1931740780807678250, 349943772696243034, 295962149492075370, 1160046347587177266, 13, 2211, 764336510584043514, 2219, 1470829905891965138, 8300177619815678, 8167179977420518, 53141603302714886, 2211, 8686947587918442, 2211, 494617511777422186, 1183899173947185842, 1733117721618422974, 423334704176823806, 1616359791481853762, 522415583498979074, 0, 1886584169174145810, 1436646023673207738, 2102756470226426918, 1643810970860453078, 2562265271179942034, 2193251147123792058, 2207, 2215, 5, 5, 1598670263065517270, 5, 17, 5, 2220272916447156930, 1124904292948384886, 251847779440139798, 1228315174142746022, 278780789393465318, 1669822684843743826, 918486609530198834, 2207, 2211, 5, 5, 5, 864020797910425070, 5, 1219928931881196386, 5, 1372945499815943206, 0, 1274515376215018742, 1814948331765492002, 2076156517363821042, 1670832142912694930, 17, 8635352034860502, 8608302481932134, 8440923194723990, 360285987937164186, 8995905480363010, 2211, 54039924820299134, 8943455506063334, 540430573991222390, 639509387827838366, 297235335103700414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1248
  | decide +kernel


end MUB6Joint.Seed0Native.Slab08_10
