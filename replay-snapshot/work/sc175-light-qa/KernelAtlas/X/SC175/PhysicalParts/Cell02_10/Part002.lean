import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_10.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_5_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_4.r T4_5.r T5_0.l suffix2256 = some suffix2268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_4.r T4_5.r T5_0.l ([0, 1, 0, 291, 291, 291, 1, 291, 291, 291, 1, 2255650185137750022] ++ tail) = some tail from by
      intro tail
      rfl) suffix2268
  | decide +kernel

theorem ok_root_4_5_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_4.r T4_5.r T5_0.r suffix2268 = some suffix2381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_4.r T4_5.r T5_0.r ([0, 3255054560139173894, 4007138985805287430, 0, 291, 291, 291, 291, 1, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 4197125737751130118, 291, 291, 291, 291, 291, 291, 1, 291, 291, 291, 291, 291, 291, 291, 291, 0, 291, 291, 291, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 2922315428907130886, 3345698358086713350, 1, 1, 3701043650412400646, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 3917823250382409734, 291, 1, 3298753624743084038, 1, 3192532024885534726] ++ tail) = some tail from by
      intro tail
      rfl) suffix2381
  | decide +kernel

theorem ok_root_4_5_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_4.v).add T4_5.v).add T5_0.v) T1_2 T2_10 T3_4 T4_5 T5_0 suffix307 = some suffix2381 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_10 T3_4 T4_5 T5_0 suffix308 = some suffix2381
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1415)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
            · exact ok_root_4_5_0_b0
            · exact ok_root_4_5_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
            · exact ok_root_4_5_0_b2
            · exact ok_root_4_5_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix334)
            · exact ok_root_4_5_0_b4
            · exact ok_root_4_5_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_4_5_0_b6
            · exact ok_root_4_5_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1300)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix603)
            · exact ok_root_4_5_0_b8
            · exact ok_root_4_5_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1003)
            · exact ok_root_4_5_0_b10
            · exact ok_root_4_5_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1309)
            · exact ok_root_4_5_0_b12
            · exact ok_root_4_5_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
            · exact ok_root_4_5_0_b14
            · exact ok_root_4_5_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1420)
            · exact ok_root_4_5_0_b16
            · exact ok_root_4_5_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
            · exact ok_root_4_5_0_b18
            · exact ok_root_4_5_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_4_5_0_b20
            · exact ok_root_4_5_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
            · exact ok_root_4_5_0_b22
            · exact ok_root_4_5_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1571)
            · exact ok_root_4_5_0_b24
            · exact ok_root_4_5_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
            · exact ok_root_4_5_0_b26
            · exact ok_root_4_5_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2171)
            · exact ok_root_4_5_0_b28
            · exact ok_root_4_5_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
            · exact ok_root_4_5_0_b30
            · exact ok_root_4_5_0_b31

theorem ok_root_4_5_1 : run_root_4_5 T5_1 suffix2381 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_1 ([0, 0, 3724483930204896430, 3725240325233449986, 3724739154274163790, 3951392471652506114, 3996120905385253274, 0, 3404728433929526250, 3535333037904796666, 3242599105042307898, 4085801879907342554, 4247298740685117354, 0, 0, 4610062852311634758, 0, 5, 3581063848016223122, 5, 3816293639760386282, 5, 5, 3654445579682977882, 0, 3571564334016371634, 3341678580362238754, 3870082156646635514, 3986802522982454890, 3423446983577180890, 3386899599531711146, 3681326847989126970, 3744193143319303498, 0, 4096739464099927802, 4231918281050559810, 5, 3997845458419455202, 0, 4457266083723743814, 4042847077469433966, 4169251212039819726, 3754880541297152006, 3701536153603710982] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_4_5_2 : run_root_4_5 T5_2 suffix2425 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_4_5_3 : run_root_4_5 T5_3 suffix2425 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_4_5_4 : run_root_4_5 T5_4 suffix2425 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_4_5_5 : run_root_4_5 T5_5 suffix2425 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_4_5_6 : run_root_4_5 T5_6 suffix2425 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_4_5_7 : run_root_4_5 T5_7 suffix2425 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_4_5_8 : run_root_4_5 T5_8 suffix2425 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_4_5_9 : run_root_4_5 T5_9 suffix2425 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_4_5_10 : run_root_4_5 T5_10 suffix2425 = some suffix2425 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2425
  | decide +kernel

theorem ok_root_4_5_11 : run_root_4_5 T5_11 suffix2425 = some suffix2433 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_11 ([0, 3406471748905313770, 3054655923922669574, 0, 13, 1910924828755466842, 2451198601024082986, 2479495485348825122] ++ tail) = some tail from by
      intro tail
      rfl) suffix2433
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix307 = some suffix2433 := by
  have h12 : allH [] run_root_4_5 suffix2433 = some suffix2433 := rfl
  have h11 := prepend (f := run_root_4_5) ok_root_4_5_11 h12
  have h10 := prepend (f := run_root_4_5) ok_root_4_5_10 h11
  have h9 := prepend (f := run_root_4_5) ok_root_4_5_9 h10
  have h8 := prepend (f := run_root_4_5) ok_root_4_5_8 h9
  have h7 := prepend (f := run_root_4_5) ok_root_4_5_7 h8
  have h6 := prepend (f := run_root_4_5) ok_root_4_5_6 h7
  have h5 := prepend (f := run_root_4_5) ok_root_4_5_5 h6
  have h4 := prepend (f := run_root_4_5) ok_root_4_5_4 h5
  have h3 := prepend (f := run_root_4_5) ok_root_4_5_3 h4
  have h2 := prepend (f := run_root_4_5) ok_root_4_5_2 h3
  have h1 := prepend (f := run_root_4_5) ok_root_4_5_1 h2
  have h0 := prepend (f := run_root_4_5) ok_root_4_5_0 h1
  exact h0

theorem ok_root_4_6 : run_root_4 T4_6 suffix2433 = some suffix2458 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([0, 2612094642416939606, 0, 17, 2756210242339169490, 2224785211573471682, 17, 2567059852785373318, 3413736968727077922, 2677410107183099910, 0, 1, 3155214888551505926, 1847895045302308870, 0, 2154017348580573190, 3153372958648910334, 1, 0, 1, 1, 0, 3571363196601013190, 3982426715360669814, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2458
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix2458 = some suffix2459 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2459
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix2459 = some suffix2459 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2459
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix2459 = some suffix2459 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2459
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix2459 = some suffix2459 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2459
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix2459 = some suffix2459 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2459
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix209 = some suffix2459 := by
  have h12 : allH [] run_root_4 suffix2459 = some suffix2459 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix2459 = some suffix2478 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([17, 17, 3404747704669782126, 0, 2516443473638656722, 0, 2973299341930135574, 2722068769280466950, 0, 3530538718594867206, 2831715963297382406, 0, 3074517603757817862, 0, 0, 1, 2821059239717638150, 2767209686682185734, 2612094787116406290] ++ tail) = some tail from by
      intro tail
      rfl) suffix2478
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix2478 = some suffix2488 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3518782020869005318, 2930113053703401478, 0, 5, 5, 5, 2812289618798441382, 2107691740041370450, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2488
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2488 = some suffix2530 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 9, 0, 3433074123996195902, 3563942361620491366, 4165837674823929070, 3190565736294738666, 4040036260861660098, 0, 7154224225233914, 0, 9, 9, 0, 3942701998307028142, 4598895645598686318, 0, 9, 9, 4564946011063286918, 9, 4608391310650218842, 3961745324951898410, 4609551888923367162, 0, 3272244704412672006, 3654108980041863174, 2966537141170419050, 3179547516026279250, 2955619547505227202, 5, 3038602419442283786, 2440957966706264562, 5, 2080670630934568222, 0, 0, 9, 3315668272382414142, 0, 0, 6099212259495054] ++ tail) = some tail from by
      intro tail
      rfl) suffix2530
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_10.v).add T3_8.v).add v.v) T1_2 T2_10 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix2530 = some suffix2593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([0, 3127892980806077370, 9, 2380480091897064442, 0, 3315369445737811326, 3590506562547568110, 3481290210108918918, 0, 3369288552500310014, 2954368753688243246, 3235417143463349598, 3788045650739453950, 3269779816308195326, 0, 9, 2622752054533016886, 2146390029073771814, 2370101969145499382, 9, 2308036260039200342, 1722489732055214906, 9, 1244835716008766518, 9, 0, 3116499288773462730, 2774225373940681466, 2828603317696983038, 1612534954320341450, 1496342962230242694, 0, 1930129165770772054, 2072437586162388990, 1855965389761122302, 2082733107598569374, 1164667278095731886, 555327894011805166, 5356593528110902, 1245380575559544206, 772362006046412502, 0, 2540037888735546162, 17, 2495195907722850302, 17, 2233819703494963198, 1351088492878940794, 17, 1261016131375311578, 1095254314926272046, 1882513146097191578, 689560912992251662, 17, 2857387384928865374, 3072483414446059166, 2424954048749677918, 2234277734934499326, 0, 17, 2359894380155038982, 6741190172208230, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2593
  | decide +kernel

noncomputable def run_root_8_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_10.v).add T3_8.v).add T4_1.v).add v.v) T1_2 T2_10 T3_8 T4_1 v

theorem ok_root_8_1_0 : run_root_8_1 T5_0 suffix2593 = some suffix2593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2593
  | decide +kernel

theorem ok_root_8_1_1 : run_root_8_1 T5_1 suffix2593 = some suffix2608 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_1 ([0, 3371561765591469134, 0, 9, 9, 9, 9, 9, 3327189530743737002, 0, 3039433426355244614, 1849921622180744254, 2363683179176512654, 2219796126878657990, 3228364056048339930] ++ tail) = some tail from by
      intro tail
      rfl) suffix2608
  | decide +kernel

theorem ok_root_8_1_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.l T3_8.l T4_1.l T5_2.l suffix2609 = some suffix2618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.l T3_8.l T4_1.l T5_2.l ([0, 3538274202539798174, 4608891069059358590, 4519495757916544302, 3646404075904245758, 4455574687145213950, 4340454534863478782, 4591464863062040054, 3708777910719889406] ++ tail) = some tail from by
      intro tail
      rfl) suffix2618
  | decide +kernel

theorem ok_root_8_1_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.l T3_8.l T4_1.l T5_2.r suffix2618 = some suffix2619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.l T3_8.l T4_1.l T5_2.r ([4472240389243280814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2619
  | decide +kernel

theorem ok_root_8_1_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.l T3_8.l T4_1.r T5_2.l suffix2619 = some suffix2620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.l T3_8.l T4_1.r T5_2.l ([4438879358920170926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2620
  | decide +kernel

theorem ok_root_8_1_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.l T3_8.l T4_1.r T5_2.r suffix2620 = some suffix2621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.l T3_8.l T4_1.r T5_2.r ([3861416849681947394] ++ tail) = some tail from by
      intro tail
      rfl) suffix2621
  | decide +kernel

theorem ok_root_8_1_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.l T3_8.r T4_1.l T5_2.l suffix2621 = some suffix2626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.l T3_8.r T4_1.l T5_2.l ([0, 3529169314841178110, 4194207107224387582, 4609355523966467758, 3573608006036242430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2626
  | decide +kernel

theorem ok_root_8_1_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.l T3_8.r T4_1.l T5_2.r suffix2626 = some suffix2627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.l T3_8.r T4_1.l T5_2.r ([3895620638047952366] ++ tail) = some tail from by
      intro tail
      rfl) suffix2627
  | decide +kernel

theorem ok_root_8_1_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.l T3_8.r T4_1.r T5_2.l suffix2627 = some suffix2628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.l T3_8.r T4_1.r T5_2.l ([4186579645040770574] ++ tail) = some tail from by
      intro tail
      rfl) suffix2628
  | decide +kernel

theorem ok_root_8_1_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.l T3_8.r T4_1.r T5_2.r suffix2628 = some suffix2629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.l.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.l T3_8.r T4_1.r T5_2.r ([3942234614180879430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2629
  | decide +kernel

theorem ok_root_8_1_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.r T3_8.l T4_1.l T5_2.l suffix2629 = some suffix2630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.r T3_8.l T4_1.l T5_2.l ([3492579581620846206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2630
  | decide +kernel

theorem ok_root_8_1_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.r T3_8.l T4_1.l T5_2.r suffix2630 = some suffix2631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.r T3_8.l T4_1.l T5_2.r ([3644989812919770638] ++ tail) = some tail from by
      intro tail
      rfl) suffix2631
  | decide +kernel

theorem ok_root_8_1_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.r T3_8.l T4_1.r T5_2.l suffix2631 = some suffix2631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.r T3_8.l T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2631
  | decide +kernel

theorem ok_root_8_1_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.r T3_8.l T4_1.r T5_2.r suffix2631 = some suffix2631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.r T3_8.l T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2631
  | decide +kernel

theorem ok_root_8_1_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.r T3_8.r T4_1.l T5_2.l suffix2631 = some suffix2631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.l T2_10.r T3_8.r T4_1.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2631
  | decide +kernel

theorem ok_root_8_1_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.r T3_8.r T4_1.l T5_2.r suffix2631 = some suffix2632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.l T2_10.r T3_8.r T4_1.l T5_2.r ([3464652056600518222] ++ tail) = some tail from by
      intro tail
      rfl) suffix2632
  | decide +kernel

theorem ok_root_8_1_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.r T3_8.r T4_1.r T5_2.l suffix2632 = some suffix2632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.l T2_10.r T3_8.r T4_1.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2632
  | decide +kernel

theorem ok_root_8_1_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.r T3_8.r T4_1.r T5_2.r suffix2632 = some suffix2632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.l T2_10.r T3_8.r T4_1.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2632
  | decide +kernel

theorem ok_root_8_1_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_10.l T3_8.l T4_1.l T5_2.l suffix2632 = some suffix2833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_10.l T3_8.l T4_1.l T5_2.l ([0, 9, 3510400431724563830, 3417138747355098358, 4609164190149568910, 2696189265080724870, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 3484841759950917174, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 9, 3682442622439710366, 9, 2884874780485512950, 9, 3718567824294485990, 9, 0, 9, 9, 91, 91, 91, 9, 9, 9, 9, 4010467695951148886, 0, 91, 91, 1103, 91, 91, 91, 91, 91, 91, 91, 1103, 91, 91, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 0, 9, 91, 9, 91, 91, 91, 1103, 91, 91, 91, 91, 91, 9, 91, 91, 9, 9, 1103, 91, 1103, 91, 91, 91, 9, 91, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 9, 9, 9, 2074394316924423398, 9, 3173105590429019134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2833
  | decide +kernel

theorem ok_root_8_1_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_10.l T3_8.l T4_1.l T5_2.r suffix2833 = some suffix2998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_10.l T3_8.l T4_1.l T5_2.r ([0, 4472082553348045570, 4608495632825670050, 0, 4454066829468047498, 91, 91, 91, 17, 4607998267140095262, 91, 91, 91, 91, 91, 91, 4021721532040742122, 91, 17, 91, 91, 91, 91, 91, 91, 91, 91, 91, 3508311628977547282, 0, 91, 21, 91, 91, 91, 21, 91, 91, 91, 91, 91, 91, 91, 21, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 4571160806435444642, 4103952787547627406, 4095806605591846078, 3770514599695286270, 3859592755764657002, 4050664781550460270, 4184809985907104418, 3054082658756569194, 4487058570618193166, 4553147451196642206, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 618132240374085106, 91, 1999606763307819606, 91, 1234021480999973694, 91, 91, 91, 91, 91, 91, 91, 91, 91, 2882311834606397042, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 3976686295346996490, 2721963608636820638, 3825855244060187846, 2343397546125667830, 2945362881267583546, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 4247316109146986978] ++ tail) = some tail from by
      intro tail
      rfl) suffix2998
  | decide +kernel

theorem ok_root_8_1_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_10.l T3_8.l T4_1.r T5_2.l suffix2998 = some suffix3047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_10.l T3_8.l T4_1.r T5_2.l ([0, 4295964411317116310, 4610262452641274754, 4611523303662968622, 4610209122367986734, 4070111911797071454, 3462579269418658626, 4610074581423695486, 4610812088187934994, 3503331035814612030, 0, 91, 91, 4610986957999234174, 1039, 91, 91, 4610934001203526790, 91, 91, 91, 4260075794111405686, 4439551491677625446, 91, 91, 91, 91, 1039, 91, 1039, 1039, 91, 91, 1039, 91, 91, 91, 1039, 1039, 91, 91, 91, 91, 4359480243502373890, 4610793925081708986, 3592858701386104006, 9, 3575002280363662782, 4223845429814500654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3047
  | decide +kernel

theorem ok_root_8_1_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_10.l T3_8.l T4_1.r T5_2.r suffix3047 = some suffix3126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_10.l T3_8.l T4_1.r T5_2.r ([0, 4609242673918826738, 4609119125166479762, 4608262082390038394, 4078204816663256026, 4122528716720970218, 4609384660027192598, 4608407921976939570, 0, 91, 21, 1039, 91, 91, 91, 1039, 91, 91, 21, 91, 91, 91, 91, 91, 1039, 1039, 1039, 91, 91, 91, 91, 91, 91, 1039, 1039, 91, 91, 91, 91, 0, 21, 21, 91, 21, 1039, 91, 1039, 4608165342966625322, 91, 4472468205462319806, 91, 4609796252446857010, 4608978800657945882, 4222646146431982386, 0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 1039, 91, 91, 91, 91, 91, 91, 91, 91, 91, 4284579576337668306, 4204859596738665098, 4249148355424295026] ++ tail) = some tail from by
      intro tail
      rfl) suffix3126
  | decide +kernel

theorem ok_root_8_1_2_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.l suffix3127 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.l ([2615159269613121286] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_8_1_2_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.r suffix3128 = some suffix3160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3160
  | decide +kernel

theorem ok_root_8_1_2_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.l suffix3160 = some suffix3161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.l ([3611117668294299646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3161
  | decide +kernel

theorem ok_root_8_1_2_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.r suffix3161 = some suffix3193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3193
  | decide +kernel

theorem ok_root_8_1_2_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.l suffix3193 = some suffix3194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.l ([2488917261891235838] ++ tail) = some tail from by
      intro tail
      rfl) suffix3194
  | decide +kernel

theorem ok_root_8_1_2_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.r suffix3194 = some suffix3205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.r ([0, 91, 1103, 91, 91, 91, 1583, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3205
  | decide +kernel

theorem ok_root_8_1_2_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.l suffix3205 = some suffix3206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.l ([3408164993824534438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3206
  | decide +kernel

theorem ok_root_8_1_2_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.r suffix3206 = some suffix3224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 1103, 91, 1103, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3224
  | decide +kernel

theorem ok_root_8_1_2_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.l suffix3224 = some suffix3225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.l ([2435156374193868350] ++ tail) = some tail from by
      intro tail
      rfl) suffix3225
  | decide +kernel

theorem ok_root_8_1_2_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.r suffix3225 = some suffix3226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.r ([2749722570806947838] ++ tail) = some tail from by
      intro tail
      rfl) suffix3226
  | decide +kernel

theorem ok_root_8_1_2_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.l suffix3226 = some suffix3227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.l ([3003027088825569046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3227
  | decide +kernel

theorem ok_root_8_1_2_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.r suffix3227 = some suffix3228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.r ([3529345867901829118] ++ tail) = some tail from by
      intro tail
      rfl) suffix3228
  | decide +kernel

theorem ok_root_8_1_2_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.l suffix3228 = some suffix3228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3228
  | decide +kernel

theorem ok_root_8_1_2_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.r suffix3228 = some suffix3229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.r ([2560439136302682110] ++ tail) = some tail from by
      intro tail
      rfl) suffix3229
  | decide +kernel

theorem ok_root_8_1_2_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.l suffix3229 = some suffix3229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3229
  | decide +kernel

theorem ok_root_8_1_2_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.r suffix3229 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.r ([3353590734263083006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_8_1_2_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.l suffix3230 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.l ([0, 91, 91, 91, 91, 1103, 91, 91, 91, 91, 91, 91, 91, 1103, 91, 1103, 1103, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_8_1_2_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.r suffix3252 = some suffix3285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.l T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3285
  | decide +kernel

theorem ok_root_8_1_2_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.l suffix3285 = some suffix3318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.l ([0, 91, 91, 1103, 91, 1103, 91, 1103, 91, 91, 91, 91, 91, 91, 91, 1103, 91, 1103, 91, 1103, 91, 1103, 91, 1103, 91, 91, 91, 1103, 91, 1103, 91, 1103, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3318
  | decide +kernel

theorem ok_root_8_1_2_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.r suffix3318 = some suffix3351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.l T3_8.r.l T4_1.l.r T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3351
  | decide +kernel

theorem ok_root_8_1_2_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.l suffix3351 = some suffix3357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.l ([0, 91, 91, 1103, 1103, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3357
  | decide +kernel

theorem ok_root_8_1_2_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.r suffix3357 = some suffix3386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.l T5_2.l.r ([0, 91, 91, 91, 91, 1103, 1103, 91, 91, 91, 91, 91, 1583, 91, 91, 1103, 91, 91, 91, 1103, 1103, 91, 91, 91, 91, 91, 1103, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3386
  | decide +kernel

theorem ok_root_8_1_2_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.l suffix3386 = some suffix3408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.l ([0, 1103, 91, 1103, 91, 1103, 1103, 91, 91, 1103, 1103, 91, 1103, 91, 1103, 1103, 1103, 91, 1103, 91, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix3408
  | decide +kernel

theorem ok_root_8_1_2_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.r suffix3408 = some suffix3441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.l T3_8.r.r T4_1.l.r T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3441
  | decide +kernel

theorem ok_root_8_1_2_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.l suffix3441 = some suffix3442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3442
  | decide +kernel

theorem ok_root_8_1_2_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.r suffix3442 = some suffix3471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.l T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3471
  | decide +kernel

theorem ok_root_8_1_2_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.l suffix3471 = some suffix3472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.l ([2327364600713735494] ++ tail) = some tail from by
      intro tail
      rfl) suffix3472
  | decide +kernel

theorem ok_root_8_1_2_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.r suffix3472 = some suffix3505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.r T3_8.r.l T4_1.l.r T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3505
  | decide +kernel

theorem ok_root_8_1_2_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.l suffix3505 = some suffix3506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.l ([1606555924647054758] ++ tail) = some tail from by
      intro tail
      rfl) suffix3506
  | decide +kernel

theorem ok_root_8_1_2_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.r suffix3506 = some suffix3522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.l T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 503157196849810686, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3522
  | decide +kernel

theorem ok_root_8_1_2_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.l suffix3522 = some suffix3523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.l ([2165375442379165238] ++ tail) = some tail from by
      intro tail
      rfl) suffix3523
  | decide +kernel

theorem ok_root_8_1_2_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.r suffix3523 = some suffix3550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.l.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_10.l.r T3_8.r.r T4_1.l.r T5_2.l.r ([0, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix3550
  | decide +kernel

theorem ok_root_8_1_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_10.l T3_8.r T4_1.l T5_2.l suffix3126 = some suffix3550 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_10.l T3_8.r T4_1.l T5_2.l suffix3127 = some suffix3550
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3224)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
            · exact ok_root_8_1_2_b20_b0
            · exact ok_root_8_1_2_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
            · exact ok_root_8_1_2_b20_b2
            · exact ok_root_8_1_2_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
            · exact ok_root_8_1_2_b20_b4
            · exact ok_root_8_1_2_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3206)
            · exact ok_root_8_1_2_b20_b6
            · exact ok_root_8_1_2_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
            · exact ok_root_8_1_2_b20_b8
            · exact ok_root_8_1_2_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3227)
            · exact ok_root_8_1_2_b20_b10
            · exact ok_root_8_1_2_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3229)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
            · exact ok_root_8_1_2_b20_b12
            · exact ok_root_8_1_2_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3229)
            · exact ok_root_8_1_2_b20_b14
            · exact ok_root_8_1_2_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3441)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3351)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
            · exact ok_root_8_1_2_b20_b16
            · exact ok_root_8_1_2_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3318)
            · exact ok_root_8_1_2_b20_b18
            · exact ok_root_8_1_2_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3357)
            · exact ok_root_8_1_2_b20_b20
            · exact ok_root_8_1_2_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3408)
            · exact ok_root_8_1_2_b20_b22
            · exact ok_root_8_1_2_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3442)
            · exact ok_root_8_1_2_b20_b24
            · exact ok_root_8_1_2_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
            · exact ok_root_8_1_2_b20_b26
            · exact ok_root_8_1_2_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3506)
            · exact ok_root_8_1_2_b20_b28
            · exact ok_root_8_1_2_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3523)
            · exact ok_root_8_1_2_b20_b30
            · exact ok_root_8_1_2_b20_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_10
