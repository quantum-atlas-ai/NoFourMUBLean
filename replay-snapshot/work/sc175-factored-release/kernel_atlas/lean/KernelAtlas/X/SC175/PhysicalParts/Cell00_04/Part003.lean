import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_04.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_3_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.l T4_3.r T5_0.r suffix2097 = some suffix2109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.l T4_3.r T5_0.r ([0, 17, 3287635809222715786, 17, 17, 3544341004819596970, 3778527833875850898, 17, 17, 3215578429639887050, 3395722140435097850, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2109
  | decide +kernel

theorem ok_root_9_3_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.r T4_3.l T5_0.l suffix2109 = some suffix2109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.r T4_3.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2109
  | decide +kernel

theorem ok_root_9_3_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.r T4_3.l T5_0.r suffix2109 = some suffix2109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.r T4_3.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2109
  | decide +kernel

theorem ok_root_9_3_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.r T4_3.r T5_0.l suffix2109 = some suffix2110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.r T4_3.r T5_0.l ([2531031338221889858] ++ tail) = some tail from by
      intro tail
      rfl) suffix2110
  | decide +kernel

theorem ok_root_9_3_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.r T4_3.r T5_0.r suffix2110 = some suffix2111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.r T4_3.r T5_0.r ([2828268922846386642] ++ tail) = some tail from by
      intro tail
      rfl) suffix2111
  | decide +kernel

theorem ok_root_9_3_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_9.v).add T4_3.v).add T5_0.v) T1_0 T2_4 T3_9 T4_3 T5_0 suffix1658 = some suffix2111 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_4 T3_9 T4_3 T5_0 suffix1659 = some suffix2111
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1660)
            · exact ok_root_9_3_0_b0
            · exact ok_root_9_3_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
            · exact ok_root_9_3_0_b2
            · exact ok_root_9_3_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
            · exact ok_root_9_3_0_b4
            · exact ok_root_9_3_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
            · exact ok_root_9_3_0_b6
            · exact ok_root_9_3_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_9_3_0_b8
            · exact ok_root_9_3_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_9_3_0_b10
            · exact ok_root_9_3_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
            · exact ok_root_9_3_0_b12
            · exact ok_root_9_3_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
            · exact ok_root_9_3_0_b14
            · exact ok_root_9_3_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1676)
            · exact ok_root_9_3_0_b16
            · exact ok_root_9_3_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1706)
            · exact ok_root_9_3_0_b18
            · exact ok_root_9_3_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2080)
            · exact ok_root_9_3_0_b20
            · exact ok_root_9_3_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2082)
            · exact ok_root_9_3_0_b22
            · exact ok_root_9_3_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2095)
            · exact ok_root_9_3_0_b24
            · exact ok_root_9_3_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2097)
            · exact ok_root_9_3_0_b26
            · exact ok_root_9_3_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2109)
            · exact ok_root_9_3_0_b28
            · exact ok_root_9_3_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2110)
            · exact ok_root_9_3_0_b30
            · exact ok_root_9_3_0_b31

theorem ok_root_9_3_1 : run_root_9_3 T5_1 suffix2111 = some suffix2262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_1 ([0, 3341678781973797950, 3472283557555165994, 5, 3179961989380185246, 0, 3341678781965425710, 3333251545360767906, 3395722123204451066, 3625792032988994234, 2963781050708270238, 2999440892630146286, 5, 3472283033720617658, 3562355129121151330, 3895621145747265938, 3314657261619592170, 3287635818180975378, 5, 3072236109338516494, 3117909135438387986, 0, 719, 719, 719, 719, 2891582822185704790, 2973130718084865102, 719, 719, 275, 3877703229634517594, 275, 719, 275, 3369078135403322258, 275, 3643419669668305706, 275, 719, 275, 719, 275, 2676583000619097126, 275, 719, 275, 3752410761981335930, 275, 719, 275, 3162571598406359850, 275, 275, 3388230314353498554, 2568198220622601350, 5, 0, 2540618684745915854, 5, 2468236107427356302, 2657896636780387614, 5, 5, 2126340656069615326, 5, 2972594847560506614, 3018026157204315198, 2990398448790093014, 3116832884812422214, 2675665083811503446, 5, 2639320039534108134, 5, 275, 2361392865399020766, 275, 2271303349359877414, 1901911980831153734, 5, 1622618765650829110, 1983169944791031230, 275, 2784388234392640526, 275, 2829296781806803982, 275, 5, 275, 2469162940591250654, 2703763048224529258, 3751584882275392146, 3581247896797846058, 0, 275, 4048743284137580842, 275, 4228887234730465178, 275, 3733491559228791498, 275, 3814556386688645554, 3895621196889126962, 4093779288875702322, 4003707630703118066, 4255908858155718338, 3661434179432405394, 3832570725152422330, 275, 3904628344796928170, 275, 4292350256458307618, 275, 275, 275, 275, 275, 275, 275, 4607276946681009882, 275, 4607531930006484218, 275, 4102926934088882482, 275, 275, 4112549250271819778, 3108106868690525082, 3099591795495934746, 3251870586648927026, 3225613437522418290, 3442282130141362474, 0, 5, 5, 2000991374488378686, 5, 2730182800555645938, 2648933628477709342, 5, 5, 3386714190202370826, 0, 3422743635237280210, 3922642494571428026, 4129808163187693162, 4526300200268248658, 3598436398597675682, 3652426997722143042, 3724897484573514098, 2973148830071003642] ++ tail) = some tail from by
      intro tail
      rfl) suffix2262
  | decide +kernel

theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix2262 = some suffix2263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2263
  | decide +kernel

theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix2263 = some suffix2263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2263
  | decide +kernel

theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix2263 = some suffix2263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2263
  | decide +kernel

theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix2263 = some suffix2263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2263
  | decide +kernel

theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix2263 = some suffix2263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2263
  | decide +kernel

theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix2263 = some suffix2263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2263
  | decide +kernel

theorem ok_root_9_3_8 : run_root_9_3 T5_8 suffix2263 = some suffix2263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2263
  | decide +kernel

theorem ok_root_9_3_9 : run_root_9_3 T5_9 suffix2263 = some suffix2263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2263
  | decide +kernel

theorem ok_root_9_3_10 : run_root_9_3 T5_10 suffix2263 = some suffix2263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2263
  | decide +kernel

theorem ok_root_9_3_11 : run_root_9_3 T5_11 suffix2263 = some suffix2265 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_3 T5_11 ([0, 1855896459391298034] ++ tail) = some tail from by
      intro tail
      rfl) suffix2265
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix1658 = some suffix2265 := by
  have h12 : allH [] run_root_9_3 suffix2265 = some suffix2265 := rfl
  have h11 := prepend (f := run_root_9_3) ok_root_9_3_11 h12
  have h10 := prepend (f := run_root_9_3) ok_root_9_3_10 h11
  have h9 := prepend (f := run_root_9_3) ok_root_9_3_9 h10
  have h8 := prepend (f := run_root_9_3) ok_root_9_3_8 h9
  have h7 := prepend (f := run_root_9_3) ok_root_9_3_7 h8
  have h6 := prepend (f := run_root_9_3) ok_root_9_3_6 h7
  have h5 := prepend (f := run_root_9_3) ok_root_9_3_5 h6
  have h4 := prepend (f := run_root_9_3) ok_root_9_3_4 h5
  have h3 := prepend (f := run_root_9_3) ok_root_9_3_3 h4
  have h2 := prepend (f := run_root_9_3) ok_root_9_3_2 h3
  have h1 := prepend (f := run_root_9_3) ok_root_9_3_1 h2
  have h0 := prepend (f := run_root_9_3) ok_root_9_3_0 h1
  exact h0

noncomputable def run_root_9_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_4.v).add T3_9.v).add T4_4.v).add v.v) T1_0 T2_4 T3_9 T4_4 v

theorem ok_root_9_4_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.l T4_4.l T5_0.l suffix2266 = some suffix2267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.l T4_4.l T5_0.l ([2846635600359426490] ++ tail) = some tail from by
      intro tail
      rfl) suffix2267
  | decide +kernel

theorem ok_root_9_4_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.l T4_4.l T5_0.r suffix2267 = some suffix2276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.l T4_4.l T5_0.r ([0, 13, 3188557157488183682, 3206923570884544386, 13, 2855361325655599882, 13, 3350686469589895274, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2276
  | decide +kernel

theorem ok_root_9_4_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.l T4_4.r T5_0.l suffix2276 = some suffix2276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2276
  | decide +kernel

theorem ok_root_9_4_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.l T4_4.r T5_0.r suffix2276 = some suffix2277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.l T4_4.r T5_0.r ([3037128188853052422] ++ tail) = some tail from by
      intro tail
      rfl) suffix2277
  | decide +kernel

theorem ok_root_9_4_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.r T4_4.l T5_0.l suffix2277 = some suffix2277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.r T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2277
  | decide +kernel

theorem ok_root_9_4_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.r T4_4.l T5_0.r suffix2277 = some suffix2278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.r T4_4.l T5_0.r ([2486892988996987442] ++ tail) = some tail from by
      intro tail
      rfl) suffix2278
  | decide +kernel

theorem ok_root_9_4_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.r T4_4.r T5_0.l suffix2278 = some suffix2278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_4.l T3_9.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2278
  | decide +kernel

theorem ok_root_9_4_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.r T4_4.r T5_0.r suffix2278 = some suffix2279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_4.l T3_9.r T4_4.r T5_0.r ([2352686598809741186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2279
  | decide +kernel

theorem ok_root_9_4_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.l T4_4.l T5_0.l suffix2279 = some suffix2279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.l T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2279
  | decide +kernel

theorem ok_root_9_4_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.l T4_4.l T5_0.r suffix2279 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.l T4_4.l T5_0.r ([3395722792557962738] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_9_4_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.l T4_4.r T5_0.l suffix2280 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.l T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_9_4_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.l T4_4.r T5_0.r suffix2280 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.l T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_9_4_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.r T4_4.l T5_0.l suffix2280 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.r T4_4.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_9_4_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.r T4_4.l T5_0.r suffix2280 = some suffix2281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.r T4_4.l T5_0.r ([2990645236982843506] ++ tail) = some tail from by
      intro tail
      rfl) suffix2281
  | decide +kernel

theorem ok_root_9_4_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.r T4_4.r T5_0.l suffix2281 = some suffix2281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.l T2_4.r T3_9.r T4_4.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2281
  | decide +kernel

theorem ok_root_9_4_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.r T4_4.r T5_0.r suffix2281 = some suffix2281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.l T2_4.r T3_9.r T4_4.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2281
  | decide +kernel

theorem ok_root_9_4_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.l T4_4.l T5_0.l suffix2281 = some suffix2290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.l T4_4.l T5_0.l ([0, 13, 13, 2073032241061841282, 2091459781065607274, 1667761223022127882, 13, 2774929850042713986, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2290
  | decide +kernel

theorem ok_root_9_4_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.l suffix2291 = some suffix2292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.l ([2693680338955495826] ++ tail) = some tail from by
      intro tail
      rfl) suffix2292
  | decide +kernel

theorem ok_root_9_4_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.r suffix2292 = some suffix2325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.r ([0, 2999485309418211786, 55, 55, 55, 13, 55, 55, 55, 3233593145088256250, 3350686495275763914, 3287671704987731970, 3449765867106224042, 13, 3143521032667195890, 939, 55, 939, 719, 939, 55, 939, 55, 55, 55, 939, 939, 939, 939, 939, 939, 939, 55] ++ tail) = some tail from by
      intro tail
      rfl) suffix2325
  | decide +kernel

theorem ok_root_9_4_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.l suffix2325 = some suffix2326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.l ([2631122524887132170] ++ tail) = some tail from by
      intro tail
      rfl) suffix2326
  | decide +kernel

theorem ok_root_9_4_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.r suffix2326 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.r ([3009178603350591162] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_9_4_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.l suffix2327 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.l ([2297557085977570050] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_9_4_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.r suffix2328 = some suffix2358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.r ([0, 13, 55, 55, 55, 13, 13, 55, 13, 13, 13, 55, 13, 13, 939, 55, 55, 55, 13, 2162202807318383950, 13, 55, 939, 939, 939, 55, 13, 2585189328738077822, 939, 55] ++ tail) = some tail from by
      intro tail
      rfl) suffix2358
  | decide +kernel

theorem ok_root_9_4_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.l suffix2358 = some suffix2359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2359
  | decide +kernel

theorem ok_root_9_4_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.r suffix2359 = some suffix2360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.r ([2378876965867415922] ++ tail) = some tail from by
      intro tail
      rfl) suffix2360
  | decide +kernel

theorem ok_root_9_4_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.l suffix2360 = some suffix2361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.l ([3251607723730831370] ++ tail) = some tail from by
      intro tail
      rfl) suffix2361
  | decide +kernel

theorem ok_root_9_4_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.r suffix2361 = some suffix2362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.r ([3458772946487510930] ++ tail) = some tail from by
      intro tail
      rfl) suffix2362
  | decide +kernel

theorem ok_root_9_4_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.l suffix2362 = some suffix2363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.l ([3180069098711950922] ++ tail) = some tail from by
      intro tail
      rfl) suffix2363
  | decide +kernel

theorem ok_root_9_4_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.r suffix2363 = some suffix2364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.r ([3634616002180408498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2364
  | decide +kernel

theorem ok_root_9_4_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.l suffix2364 = some suffix2365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2365
  | decide +kernel

theorem ok_root_9_4_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.r suffix2365 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.r ([3071463627641285058] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_9_4_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.l suffix2366 = some suffix2367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2367
  | decide +kernel

theorem ok_root_9_4_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.r suffix2367 = some suffix2368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.r ([2999810764952414186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2368
  | decide +kernel

theorem ok_root_9_4_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.l suffix2368 = some suffix2401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.l ([0, 275, 275, 2280109854400768250, 939, 275, 275, 13, 939, 275, 275, 2703039381470291970, 275, 275, 275, 939, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2401
  | decide +kernel

theorem ok_root_9_4_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.r suffix2401 = some suffix2434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.r ([0, 275, 275, 719, 55, 275, 275, 939, 55, 275, 275, 275, 719, 275, 275, 275, 939, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2434
  | decide +kernel

theorem ok_root_9_4_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.l suffix2434 = some suffix2435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.l ([2199484685370787730] ++ tail) = some tail from by
      intro tail
      rfl) suffix2435
  | decide +kernel

theorem ok_root_9_4_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.r suffix2435 = some suffix2468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.r ([0, 939, 55, 2505711713227388434, 55, 55, 55, 55, 55, 939, 939, 939, 55, 939, 55, 939, 55, 719, 719, 2253993609973380538, 55, 939, 55, 939, 55, 939, 719, 939, 939, 275, 939, 939, 55] ++ tail) = some tail from by
      intro tail
      rfl) suffix2468
  | decide +kernel

theorem ok_root_9_4_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.l suffix2468 = some suffix2498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.l ([0, 13, 275, 13, 939, 13, 13, 13, 275, 275, 13, 939, 13, 939, 275, 275, 13, 275, 13, 275, 13, 1172637942936759422, 275, 275, 275, 275, 275, 275, 13, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2498
  | decide +kernel

theorem ok_root_9_4_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.r suffix2498 = some suffix2531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.r ([0, 275, 939, 939, 55, 1667343409491684686, 1739198693804834334, 939, 55, 275, 275, 939, 55, 939, 939, 939, 939, 275, 275, 275, 55, 275, 275, 939, 939, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2531
  | decide +kernel

theorem ok_root_9_4_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.l suffix2531 = some suffix2532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.l ([1686074576958302658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2532
  | decide +kernel

theorem ok_root_9_4_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.r suffix2532 = some suffix2565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.r ([0, 55, 55, 55, 55, 55, 55, 55, 55, 939, 55, 939, 55, 939, 55, 939, 55, 939, 55, 939, 55, 939, 55, 939, 55, 939, 55, 939, 55, 939, 55, 939, 55] ++ tail) = some tail from by
      intro tail
      rfl) suffix2565
  | decide +kernel

theorem ok_root_9_4_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.l suffix2565 = some suffix2566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.l ([3098872364258674362] ++ tail) = some tail from by
      intro tail
      rfl) suffix2566
  | decide +kernel

theorem ok_root_9_4_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.r suffix2566 = some suffix2599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.r ([0, 275, 275, 275, 939, 275, 275, 275, 275, 275, 275, 939, 939, 275, 275, 275, 939, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2599
  | decide +kernel

theorem ok_root_9_4_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.l suffix2599 = some suffix2600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.l ([3018414500848235698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2600
  | decide +kernel

theorem ok_root_9_4_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.r suffix2600 = some suffix2627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.r ([0, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 275, 939, 939, 939, 275, 275, 939, 939, 939, 939, 939, 275, 275, 939, 939] ++ tail) = some tail from by
      intro tail
      rfl) suffix2627
  | decide +kernel

theorem ok_root_9_4_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.l suffix2627 = some suffix2628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.l ([2513624315218430322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2628
  | decide +kernel

theorem ok_root_9_4_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.r suffix2628 = some suffix2661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.r ([0, 275, 275, 275, 939, 275, 939, 939, 939, 275, 275, 939, 939, 939, 939, 939, 939, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275, 275] ++ tail) = some tail from by
      intro tail
      rfl) suffix2661
  | decide +kernel

theorem ok_root_9_4_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.l suffix2661 = some suffix2662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.l ([2424036107250935786] ++ tail) = some tail from by
      intro tail
      rfl) suffix2662
  | decide +kernel

theorem ok_root_9_4_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.r suffix2662 = some suffix2695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.r ([0, 939, 939, 939, 55, 939, 939, 939, 55, 939, 939, 939, 939, 939, 939, 939, 939, 275, 275, 939, 939, 939, 939, 939, 939, 275, 275, 939, 939, 939, 939, 939, 939] ++ tail) = some tail from by
      intro tail
      rfl) suffix2695
  | decide +kernel

theorem ok_root_9_4_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.l T4_4.l T5_0.r suffix2290 = some suffix2695 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_4.l T3_9.l T4_4.l T5_0.r suffix2291 = some suffix2695
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2360)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
            · exact ok_root_9_4_0_b17_b0
            · exact ok_root_9_4_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2326)
            · exact ok_root_9_4_0_b17_b2
            · exact ok_root_9_4_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_9_4_0_b17_b4
            · exact ok_root_9_4_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2359)
            · exact ok_root_9_4_0_b17_b6
            · exact ok_root_9_4_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2361)
            · exact ok_root_9_4_0_b17_b8
            · exact ok_root_9_4_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
            · exact ok_root_9_4_0_b17_b10
            · exact ok_root_9_4_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
            · exact ok_root_9_4_0_b17_b12
            · exact ok_root_9_4_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2367)
            · exact ok_root_9_4_0_b17_b14
            · exact ok_root_9_4_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2565)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2401)
            · exact ok_root_9_4_0_b17_b16
            · exact ok_root_9_4_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
            · exact ok_root_9_4_0_b17_b18
            · exact ok_root_9_4_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
            · exact ok_root_9_4_0_b17_b20
            · exact ok_root_9_4_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
            · exact ok_root_9_4_0_b17_b22
            · exact ok_root_9_4_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2627)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_9_4_0_b17_b24
            · exact ok_root_9_4_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2600)
            · exact ok_root_9_4_0_b17_b26
            · exact ok_root_9_4_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2628)
            · exact ok_root_9_4_0_b17_b28
            · exact ok_root_9_4_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
            · exact ok_root_9_4_0_b17_b30
            · exact ok_root_9_4_0_b17_b31

theorem ok_root_9_4_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.l T4_4.r T5_0.l suffix2695 = some suffix2696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.l T4_4.r T5_0.l ([2118771976317117938] ++ tail) = some tail from by
      intro tail
      rfl) suffix2696
  | decide +kernel

theorem ok_root_9_4_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.l T4_4.r T5_0.r suffix2696 = some suffix2709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.l T4_4.r T5_0.r ([0, 2919893594472158306, 2325409862314157930, 2937332115662652858, 2235926623884039770, 2497372802294231942, 1803563639268845658, 1794723617321256746, 1957187137614067138, 3361492305473769478, 2379470632848983658, 2640670684047561810, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2709
  | decide +kernel

theorem ok_root_9_4_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.r T4_4.l T5_0.l suffix2709 = some suffix2710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.r T4_4.l T5_0.l ([1379574828123720242] ++ tail) = some tail from by
      intro tail
      rfl) suffix2710
  | decide +kernel

theorem ok_root_9_4_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.r T4_4.l T5_0.r suffix2710 = some suffix2813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.r T4_4.l T5_0.r ([0, 13, 2045381895865339022, 13, 1874689312090262322, 13, 13, 2666306898706361202, 13, 13, 1262507625939758222, 1244387674929843582, 1217797084563180402, 0, 13, 55, 13, 55, 13, 55, 939, 55, 939, 55, 13, 13, 939, 55, 916398759429532642, 55, 13, 240841421284257574, 13, 214039725401533958, 939, 939, 939, 55, 13, 939, 13, 939, 807828782421065342, 646077427136056622, 2054477055757257522, 0, 13, 939, 939, 939, 13, 13, 13, 2873305158556367842, 939, 939, 13, 13, 275, 275, 939, 939, 13, 1811062774466567974, 13, 939, 275, 275, 939, 939, 13, 2405071732558986758, 13, 939, 13, 0, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 939, 13, 1712317834115743022, 13, 1541572473728101322] ++ tail) = some tail from by
      intro tail
      rfl) suffix2813
  | decide +kernel

theorem ok_root_9_4_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.r T4_4.r T5_0.l suffix2813 = some suffix2814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_0.r T2_4.l T3_9.r T4_4.r T5_0.l ([1407229743965243506] ++ tail) = some tail from by
      intro tail
      rfl) suffix2814
  | decide +kernel

theorem ok_root_9_4_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.r T4_4.r T5_0.r suffix2814 = some suffix2826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_0.r T2_4.l T3_9.r T4_4.r T5_0.r ([0, 13, 13, 13, 1132721178204015074, 1425753791649441818, 592394870776302546, 13, 1965183516742739986, 1992680000023643706, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2826
  | decide +kernel

theorem ok_root_9_4_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.l T4_4.l T5_0.l suffix2826 = some suffix2827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_0.r T2_4.r T3_9.l T4_4.l T5_0.l ([2981699609994863622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2827
  | decide +kernel

theorem ok_root_9_4_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.l T4_4.l T5_0.r suffix2827 = some suffix2840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_0.r T2_4.r T3_9.l T4_4.l T5_0.r ([0, 3625405858216609370, 3323664854964308058, 3458773238394455658, 3715478219578180706, 4048744128926884742, 4112331205099036678, 3233593274188973930, 3458772895484405546, 3117009908271728058, 3553542413327049810, 3688456158971635138, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2840
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_04
