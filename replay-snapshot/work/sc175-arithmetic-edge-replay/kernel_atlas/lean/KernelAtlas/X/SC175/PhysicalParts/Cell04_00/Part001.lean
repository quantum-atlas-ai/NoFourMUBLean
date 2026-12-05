import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_00.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_7_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_8.r T4_7.l T5_8.r suffix1000 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_8.r T4_7.l T5_8.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_8_7_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_8.r T4_7.r T5_8.l suffix1001 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_8.r T4_7.r T5_8.l ([3325999268181540870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_8_7_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_8.r T4_7.r T5_8.r suffix1002 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_8.r T4_7.r T5_8.r ([2876272275173003270] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_8_7_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_8.v).add T4_7.v).add T5_8.v) T1_4 T2_0 T3_8 T4_7 T5_8 suffix419 = some suffix1003 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_0 T3_8 T4_7 T5_8 suffix420 = some suffix1003
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
            · exact ok_root_8_7_8_b0
            · exact ok_root_8_7_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix422)
            · exact ok_root_8_7_8_b2
            · exact ok_root_8_7_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix424)
            · exact ok_root_8_7_8_b4
            · exact ok_root_8_7_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix426)
            · exact ok_root_8_7_8_b6
            · exact ok_root_8_7_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_8_7_8_b8
            · exact ok_root_8_7_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_8_7_8_b10
            · exact ok_root_8_7_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_8_7_8_b12
            · exact ok_root_8_7_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_8_7_8_b14
            · exact ok_root_8_7_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix442)
            · exact ok_root_8_7_8_b16
            · exact ok_root_8_7_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix455)
            · exact ok_root_8_7_8_b18
            · exact ok_root_8_7_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
            · exact ok_root_8_7_8_b20
            · exact ok_root_8_7_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
            · exact ok_root_8_7_8_b22
            · exact ok_root_8_7_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
            · exact ok_root_8_7_8_b24
            · exact ok_root_8_7_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
            · exact ok_root_8_7_8_b26
            · exact ok_root_8_7_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_8_7_8_b28
            · exact ok_root_8_7_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1002)
            · exact ok_root_8_7_8_b30
            · exact ok_root_8_7_8_b31

theorem ok_root_8_7_9 : run_root_8_7 T5_9 suffix1003 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_9 ([0, 2984182140024197126, 3353520273191919622, 0, 3434488596662407174, 3452327510836334598, 3610111050968408070, 3681931540967796742, 3344820661678116870, 0, 684544215647843254, 0, 2372426763276881926, 1984814579523252990, 297033221206439394, 611520535988861010, 8442411297954370, 0, 1, 3326964103946194950, 1553737875298267574, 2345860841811714630, 1, 0, 2966589078142128134, 2148045736841834558, 2831385018461302790, 1634311018001724238, 3353783803552321542, 2787002498793435398, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 2517147297666560078, 2840462809618059270, 3236708183039987718, 3272552721121955846, 2723988094813302790, 0, 511, 511, 511, 511, 511, 511, 511, 511, 1, 1967305140830466638, 1, 511, 511, 855, 855, 511, 511, 511, 511, 511, 511, 855, 855, 333263830224099074, 1346572781034001246, 981781202735789426, 511, 511, 486385424105191138, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 908960112297481874, 287955678641649634, 1097649828180580242, 566660246827251866, 511, 511, 511, 511, 8890359492532466, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 1179, 1364586639048209546, 223, 511, 1179, 1805763137575728154, 511, 511, 1292528770476160282, 0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 729579580619732706, 1508404103191982574, 1309833178466219098, 270178542782773034, 2337012666985074694, 1544730658469434142, 2156588094944440614, 1098875045989454994, 504399161332545482, 2498677335557386246] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix1211 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix1211 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix415 = some suffix1211 := by
  have h12 : allH [] run_root_8_7 suffix1211 = some suffix1211 := rfl
  have h11 := prepend (f := run_root_8_7) ok_root_8_7_11 h12
  have h10 := prepend (f := run_root_8_7) ok_root_8_7_10 h11
  have h9 := prepend (f := run_root_8_7) ok_root_8_7_9 h10
  have h8 := prepend (f := run_root_8_7) ok_root_8_7_8 h9
  have h7 := prepend (f := run_root_8_7) ok_root_8_7_7 h8
  have h6 := prepend (f := run_root_8_7) ok_root_8_7_6 h7
  have h5 := prepend (f := run_root_8_7) ok_root_8_7_5 h6
  have h4 := prepend (f := run_root_8_7) ok_root_8_7_4 h5
  have h3 := prepend (f := run_root_8_7) ok_root_8_7_3 h4
  have h2 := prepend (f := run_root_8_7) ok_root_8_7_2 h3
  have h1 := prepend (f := run_root_8_7) ok_root_8_7_1 h2
  have h0 := prepend (f := run_root_8_7) ok_root_8_7_0 h1
  exact h0

noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_8.v).add T4_8.v).add v.v) T1_4 T2_0 T3_8 T4_8 v

theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix1211 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix1211 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix1211 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix1211 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix1211 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_8_5 : run_root_8_8 T5_5 suffix1211 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix1211 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix1211 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix1211 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_8 ([0, 4608121944266887214, 2280830464014128930, 4544140121559532310, 0, 4607463151770087598, 3977904637138169902, 3351741810077021482, 4607594454158401878, 0, 511, 511, 955, 511, 511, 511, 955, 511, 4176238072095281158, 511, 4293287433252896774, 511, 4518041250434240518, 955, 511, 511, 4607419145526710582, 511, 511, 511, 955, 511, 4230114407817302022, 511, 4508762114281336838, 4005022880315183110, 4392190874817212422, 511, 4607849643390472262, 511, 4436053507089032158, 4607243403509838446, 4383100490292015110, 3951453897397530630, 9, 3967768024734438426, 2415701138712434242, 2352413283777042570, 0, 4481089452158468966, 4607225537481171542, 4219880811016930490, 4264917004523840554, 4598182755160015710, 4607374603548246702, 4327966944803357858, 4427046230918792202, 4607348665469591990, 4607559814312431782, 4553147654912389646, 4607445032204116486, 4607673661752459558, 4562154253923754766, 4607295871781798462, 4111794471574963538, 4102787529615877354, 3913636199463626330, 3832571689215395418, 4264916545859208498, 4345981437768492210, 4057751104532760106, 4039736860415723026, 4327967510816957326, 223, 4012716042906350738, 4499103876395811686, 4607251968626049614, 4228888044589450442, 4255909865314747466, 0, 511, 511, 4300946170226856758, 511, 511, 511, 4553147174752002830, 511, 4265857885197283334, 511, 4265348398376055158, 511, 4527004546365624326, 511, 4607507063482110230, 511, 511, 511, 3458984412185462442, 511, 511, 511, 3958672375891207674, 511, 3527312084498551550, 511, 3243453504017462618, 2352712273630697106, 1179, 511, 667, 511, 3967679420510381682, 3441101808715470642, 3424050221615158094, 2371218969881711938, 4598746377784635398, 3501200263887163606, 9, 3081952314097202578, 3261519914580388314, 3389190647837962854] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_8_8_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.l T3_8.l T4_8.l T5_9.l suffix1334 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.l T3_8.l T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_8_8_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.l T3_8.l T4_8.l T5_9.r suffix1334 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.l T3_8.l T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_8_8_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.l T3_8.l T4_8.r T5_9.l suffix1334 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.l T3_8.l T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_8_8_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.l T3_8.l T4_8.r T5_9.r suffix1334 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.l T3_8.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_8_8_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.l T3_8.r T4_8.l T5_9.l suffix1334 = some suffix1340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.l T3_8.r T4_8.l T5_9.l ([0, 5, 3861697843156086790, 3272710784039186438, 4230219968639135878, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1340
  | decide +kernel

theorem ok_root_8_8_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.l T3_8.r T4_8.l T5_9.r suffix1340 = some suffix1341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.l T3_8.r T4_8.l T5_9.r ([2012226001186060330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1341
  | decide +kernel

theorem ok_root_8_8_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.l T3_8.r T4_8.r T5_9.l suffix1341 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.l T3_8.r T4_8.r T5_9.l ([2857096864752245162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_8_8_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.l T3_8.r T4_8.r T5_9.r suffix1342 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.l T3_8.r T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_8_8_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.r T3_8.l T4_8.l T5_9.l suffix1342 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.r T3_8.l T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_8_8_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.r T3_8.l T4_8.l T5_9.r suffix1342 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.r T3_8.l T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_8_8_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.r T3_8.l T4_8.r T5_9.l suffix1342 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.r T3_8.l T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_8_8_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.r T3_8.l T4_8.r T5_9.r suffix1342 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.r T3_8.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_8_8_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.r T3_8.r T4_8.l T5_9.l suffix1342 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.l T2_0.r T3_8.r T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_8_8_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.r T3_8.r T4_8.l T5_9.r suffix1342 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.l T2_0.r T3_8.r T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_8_8_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.r T3_8.r T4_8.r T5_9.l suffix1342 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.l T2_0.r T3_8.r T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_8_8_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.r T3_8.r T4_8.r T5_9.r suffix1342 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.l T2_0.r T3_8.r T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_8_8_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.l T3_8.l T4_8.l T5_9.l suffix1342 = some suffix1346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.l T3_8.l T4_8.l T5_9.l ([0, 5, 953288538478311826, 269246912768752394] ++ tail) = some tail from by
      intro tail
      rfl) suffix1346
  | decide +kernel

theorem ok_root_8_8_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.l T3_8.l T4_8.l T5_9.r suffix1346 = some suffix1347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.l T3_8.l T4_8.l T5_9.r ([53135531507326102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1347
  | decide +kernel

theorem ok_root_8_8_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.l T3_8.l T4_8.r T5_9.l suffix1347 = some suffix1347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.l T3_8.l T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1347
  | decide +kernel

theorem ok_root_8_8_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.l T3_8.l T4_8.r T5_9.r suffix1347 = some suffix1347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.l T3_8.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1347
  | decide +kernel

theorem ok_root_8_8_9_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.l suffix1348 = some suffix1349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.l ([2470623054586180438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1349
  | decide +kernel

theorem ok_root_8_8_9_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.r suffix1349 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.r ([1201614605411939938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_8_8_9_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.l suffix1350 = some suffix1351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.l ([2244977275323184914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1351
  | decide +kernel

theorem ok_root_8_8_9_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.r suffix1351 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_8_8_9_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.l suffix1352 = some suffix1385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.l ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 955, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix1385
  | decide +kernel

theorem ok_root_8_8_9_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.r suffix1385 = some suffix1408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix1408
  | decide +kernel

theorem ok_root_8_8_9_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.l suffix1408 = some suffix1431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.l ([0, 955, 955, 955, 955, 955, 955, 955, 955, 511, 511, 955, 955, 511, 511, 955, 955, 955, 955, 955, 511, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix1431
  | decide +kernel

theorem ok_root_8_8_9_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.r suffix1431 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.r ([0, 955, 955, 955, 955, 955, 955, 511, 955, 955, 955, 511, 511, 955, 955, 955, 511, 955, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_8_8_9_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.l suffix1451 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_8_8_9_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.r suffix1451 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_8_8_9_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.l suffix1451 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_8_8_9_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.r suffix1451 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_8_8_9_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.l suffix1451 = some suffix1452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.l ([3362370338909171718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1452
  | decide +kernel

theorem ok_root_8_8_9_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.r suffix1452 = some suffix1453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.r ([2336433141406757454] ++ tail) = some tail from by
      intro tail
      rfl) suffix1453
  | decide +kernel

theorem ok_root_8_8_9_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.l suffix1453 = some suffix1454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.l ([3100652219452371822] ++ tail) = some tail from by
      intro tail
      rfl) suffix1454
  | decide +kernel

theorem ok_root_8_8_9_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.r suffix1454 = some suffix1455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.r ([2038655498919294442] ++ tail) = some tail from by
      intro tail
      rfl) suffix1455
  | decide +kernel

theorem ok_root_8_8_9_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.l suffix1455 = some suffix1486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.l ([0, 511, 511, 1704853273488758722, 5, 511, 511, 511, 511, 1777253678931629594, 5, 511, 511, 511, 511, 511, 511, 1209624491784804754, 746193315773471290, 511, 511, 511, 511, 1236936158755526730, 782477019101657370, 1362799582659172562, 953341280676731258, 511, 511, 1425814797365311594, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix1486
  | decide +kernel

theorem ok_root_8_8_9_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.r suffix1486 = some suffix1487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_8.l.l T5_9.l.r ([170422549966420634] ++ tail) = some tail from by
      intro tail
      rfl) suffix1487
  | decide +kernel

theorem ok_root_8_8_9_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.l suffix1487 = some suffix1488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.l ([1389636453879863770] ++ tail) = some tail from by
      intro tail
      rfl) suffix1488
  | decide +kernel

theorem ok_root_8_8_9_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.r suffix1488 = some suffix1489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_8.l.r T5_9.l.r ([647210700605881122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1489
  | decide +kernel

theorem ok_root_8_8_9_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.l suffix1489 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.l ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_8_8_9_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.r suffix1522 = some suffix1555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_8.l.l T5_9.l.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix1555
  | decide +kernel

theorem ok_root_8_8_9_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.l suffix1555 = some suffix1588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.l ([0, 511, 511, 955, 955, 511, 511, 955, 955, 955, 511, 955, 955, 511, 511, 955, 955, 511, 511, 955, 955, 511, 511, 955, 955, 1677638324886632594, 511, 955, 955, 511, 511, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix1588
  | decide +kernel

theorem ok_root_8_8_9_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.r suffix1588 = some suffix1621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_8.l.r T5_9.l.r ([0, 511, 511, 955, 955, 511, 511, 955, 955, 511, 955, 955, 955, 511, 511, 955, 955, 511, 511, 955, 955, 511, 511, 511, 955, 511, 511, 955, 955, 511, 511, 955, 955] ++ tail) = some tail from by
      intro tail
      rfl) suffix1621
  | decide +kernel

theorem ok_root_8_8_9_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.l suffix1621 = some suffix1622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.l ([1471255126155409202] ++ tail) = some tail from by
      intro tail
      rfl) suffix1622
  | decide +kernel

theorem ok_root_8_8_9_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.r suffix1622 = some suffix1623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_8.l.l T5_9.l.r ([692673058283395346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1623
  | decide +kernel

theorem ok_root_8_8_9_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.l suffix1623 = some suffix1624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1624
  | decide +kernel

theorem ok_root_8_8_9_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.r suffix1624 = some suffix1625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_8.l.r T5_9.l.r ([989440291820960250] ++ tail) = some tail from by
      intro tail
      rfl) suffix1625
  | decide +kernel

theorem ok_root_8_8_9_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.l suffix1625 = some suffix1626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.l ([1975816279088370722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1626
  | decide +kernel

theorem ok_root_8_8_9_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.r suffix1626 = some suffix1627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.l.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_8.l.l T5_9.l.r ([756241855619716898] ++ tail) = some tail from by
      intro tail
      rfl) suffix1627
  | decide +kernel

theorem ok_root_8_8_9_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.l suffix1627 = some suffix1628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.l.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.l ([2002117069670512498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1628
  | decide +kernel

theorem ok_root_8_8_9_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.r suffix1628 = some suffix1629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_8.l.r.v).add T5_9.l.r.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_8.l.r T5_9.l.r ([1115628861929101618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1629
  | decide +kernel

theorem ok_root_8_8_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.l T3_8.r T4_8.l T5_9.l suffix1347 = some suffix1629 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_0.l T3_8.r T4_8.l T5_9.l suffix1348 = some suffix1629
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1455)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1352)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1349)
            · exact ok_root_8_8_9_b20_b0
            · exact ok_root_8_8_9_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
            · exact ok_root_8_8_9_b20_b2
            · exact ok_root_8_8_9_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1408)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1385)
            · exact ok_root_8_8_9_b20_b4
            · exact ok_root_8_8_9_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1431)
            · exact ok_root_8_8_9_b20_b6
            · exact ok_root_8_8_9_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
            · exact ok_root_8_8_9_b20_b8
            · exact ok_root_8_8_9_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
            · exact ok_root_8_8_9_b20_b10
            · exact ok_root_8_8_9_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1452)
            · exact ok_root_8_8_9_b20_b12
            · exact ok_root_8_8_9_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1454)
            · exact ok_root_8_8_9_b20_b14
            · exact ok_root_8_8_9_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1621)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1489)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1486)
            · exact ok_root_8_8_9_b20_b16
            · exact ok_root_8_8_9_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
            · exact ok_root_8_8_9_b20_b18
            · exact ok_root_8_8_9_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1522)
            · exact ok_root_8_8_9_b20_b20
            · exact ok_root_8_8_9_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1588)
            · exact ok_root_8_8_9_b20_b22
            · exact ok_root_8_8_9_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1625)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1622)
            · exact ok_root_8_8_9_b20_b24
            · exact ok_root_8_8_9_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1624)
            · exact ok_root_8_8_9_b20_b26
            · exact ok_root_8_8_9_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
            · exact ok_root_8_8_9_b20_b28
            · exact ok_root_8_8_9_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
            · exact ok_root_8_8_9_b20_b30
            · exact ok_root_8_8_9_b20_b31

theorem ok_root_8_8_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.l T3_8.r T4_8.l T5_9.r suffix1629 = some suffix1639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.l T3_8.r T4_8.l T5_9.r ([0, 711565318782170970, 584770766704908842, 8362997587270538, 8152311800175718, 8696622392507154, 8301502002265182, 8274865059466382, 8978242828204466, 368528036753398506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1639
  | decide +kernel

theorem ok_root_8_8_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.l T3_8.r T4_8.r T5_9.l suffix1639 = some suffix1648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.l T3_8.r T4_8.r T5_9.l ([0, 2730583436203030602, 1758790628137941442, 980107783153093474, 1929329773573442202, 1061040635050404778, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1648
  | decide +kernel

theorem ok_root_8_8_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.l T3_8.r T4_8.r T5_9.r suffix1648 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.l T3_8.r T4_8.r T5_9.r ([0, 5, 341071333031951558, 8081754312101190, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_8_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.r T3_8.l T4_8.l T5_9.l suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.l.v) T1_4.r T2_0.r T3_8.l T4_8.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_8_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.r T3_8.l T4_8.l T5_9.r suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.l.v).add T5_9.r.v) T1_4.r T2_0.r T3_8.l T4_8.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_8_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.r T3_8.l T4_8.r T5_9.l suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.l.v) T1_4.r T2_0.r T3_8.l T4_8.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_8_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.r T3_8.l T4_8.r T5_9.r suffix1653 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_8.r.v).add T5_9.r.v) T1_4.r T2_0.r T3_8.l T4_8.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_00
