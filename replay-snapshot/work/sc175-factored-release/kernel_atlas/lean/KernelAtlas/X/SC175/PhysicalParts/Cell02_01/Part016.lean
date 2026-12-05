import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_01.Part015

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_10_3_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.l suffix17854 = some suffix17881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.l ([0, 643, 1067, 1067, 643, 1067, 1067, 951, 1067, 1067, 1067, 643, 1067, 1067, 1067, 643, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix17881
  | decide +kernel

theorem ok_root_9_10_3_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.r suffix17881 = some suffix17882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.r ([3198530859279850130] ++ tail) = some tail from by
      intro tail
      rfl) suffix17882
  | decide +kernel

theorem ok_root_9_10_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.l T4_10.r T5_3.r suffix17556 = some suffix17882 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_9.l T4_10.r T5_3.r suffix17557 = some suffix17882
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17633)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17563)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17560)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17558)
            · exact ok_root_9_10_3_b27_b0
            · exact ok_root_9_10_3_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17560)
            · exact ok_root_9_10_3_b27_b2
            · exact ok_root_9_10_3_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17561)
            · exact ok_root_9_10_3_b27_b4
            · exact ok_root_9_10_3_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17563)
            · exact ok_root_9_10_3_b27_b6
            · exact ok_root_9_10_3_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17599)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17596)
            · exact ok_root_9_10_3_b27_b8
            · exact ok_root_9_10_3_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17598)
            · exact ok_root_9_10_3_b27_b10
            · exact ok_root_9_10_3_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17630)
            · exact ok_root_9_10_3_b27_b12
            · exact ok_root_9_10_3_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17632)
            · exact ok_root_9_10_3_b27_b14
            · exact ok_root_9_10_3_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17704)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17669)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17667)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17666)
            · exact ok_root_9_10_3_b27_b16
            · exact ok_root_9_10_3_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17668)
            · exact ok_root_9_10_3_b27_b18
            · exact ok_root_9_10_3_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17701)
            · exact ok_root_9_10_3_b27_b20
            · exact ok_root_9_10_3_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17703)
            · exact ok_root_9_10_3_b27_b22
            · exact ok_root_9_10_3_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17737)
            · exact ok_root_9_10_3_b27_b24
            · exact ok_root_9_10_3_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17788)
            · exact ok_root_9_10_3_b27_b26
            · exact ok_root_9_10_3_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17822)
            · exact ok_root_9_10_3_b27_b28
            · exact ok_root_9_10_3_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17881)
            · exact ok_root_9_10_3_b27_b30
            · exact ok_root_9_10_3_b27_b31

theorem ok_root_9_10_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.r T4_10.l T5_3.l suffix17882 = some suffix18057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.r T4_10.l T5_3.l ([0, 2949853594697460798, 4196587033860250010, 0, 11, 643, 11, 11, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 2183344225958644202, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 1935158402629427198, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 3065772676595031374, 2499459860045842730, 3913624988267506526, 0, 643, 643, 513405999134988978, 11, 643, 11, 643, 643, 1134903803862587378, 2256300110743940858, 108038464406026994, 643, 1238486831355136586, 0, 11, 11, 643, 643, 11, 11, 11, 11, 11, 11, 3055870804756536646, 11, 643, 643, 643, 643, 3628836487312709650, 5, 11, 11, 643, 11, 3012836089755411882, 4106824797609342082, 2949636393318258890, 2881619385208807066, 3246275568848608058, 1905018618923444402, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 2508502458832561370, 11, 11, 11, 11, 11, 11, 11, 1512963486007226366, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 2048997974495272958, 11, 11, 11, 11, 11, 11, 11, 11, 11, 3066947949731465210, 1337415163257187486, 2706659662086826922] ++ tail) = some tail from by
      intro tail
      rfl) suffix18057
  | decide +kernel

theorem ok_root_9_10_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.r T4_10.l T5_3.r suffix18057 = some suffix18209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.r T4_10.l T5_3.r ([0, 4015568662801946594, 5, 3564469940473829786, 5, 4611118934429575542, 4348940176513308170, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 3825731186534127698, 4385860711427872786, 3691158977569102394, 5, 4214426876082394634, 5, 0, 5, 5, 643, 11, 11, 11, 5, 11, 5, 5, 5, 5, 643, 5, 5, 11, 5, 643, 5, 5, 5, 5, 5, 5, 5, 0, 11, 4611174990724100582, 11, 11, 11, 5, 11, 11, 11, 11, 11, 11, 3927137603795984702, 11, 4611078534298104278, 4215289059889435198, 4611078499913085566, 11, 3927137380743004310, 11, 11, 11, 4386504826109604150, 4610813566042256246, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 5, 11, 5, 11, 11, 11, 11, 11, 11, 11, 11, 0, 5, 5, 1555, 5, 11, 5, 11, 1555, 5, 5, 1555, 5, 5, 5, 5, 5, 5, 1555, 5, 1555, 1555, 5, 5, 1555, 1555, 4278417095643182594, 4304515817220871578, 3300545930436025406, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix18209
  | decide +kernel

theorem ok_root_9_10_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.r T4_10.r T5_3.l suffix18209 = some suffix18317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.r T4_10.r T5_3.l ([0, 1712873462039777278, 2847464905295011342, 961113959386411006, 0, 11, 11, 11, 11, 643, 11, 11, 11, 11, 11, 0, 643, 643, 643, 643, 643, 643, 643, 0, 643, 643, 643, 643, 643, 11, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 888873849810481150, 2126845619896065822, 2668702232064564438, 0, 643, 643, 11, 1067, 643, 643, 7705504268189126, 1067, 1067, 106670226879052862, 0, 11, 11, 643, 643, 1935084404637220862, 11, 2531029711707217790, 11, 11, 1067, 11, 11, 11, 1067, 643, 11, 643, 643, 1067, 1067, 1067, 643, 11, 11, 1067, 643, 1067, 11, 1067, 1067, 105475122632495102, 0, 643, 643, 1067, 643, 643, 1067, 1067, 1067, 1067, 1067, 1067, 1903633905714937854, 1523942472299511806] ++ tail) = some tail from by
      intro tail
      rfl) suffix18317
  | decide +kernel

theorem ok_root_9_10_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.r T4_10.r T5_3.r suffix18317 = some suffix18414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.r T4_10.r T5_3.r ([0, 5, 2618699262329888382, 5, 2837626415929630262, 5, 0, 643, 643, 5, 643, 5, 643, 643, 643, 5, 643, 643, 5, 643, 5, 5, 5, 0, 11, 11, 643, 1067, 11, 5, 5, 11, 11, 11, 1067, 11, 11, 1067, 5, 11, 1067, 643, 1067, 1067, 5, 1067, 1067, 11, 11, 1067, 1067, 11, 11, 1067, 1067, 0, 5, 1555, 1555, 1555, 1555, 5, 1067, 1067, 1555, 1067, 1555, 1555, 1555, 0, 643, 1067, 1067, 1067, 643, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 5, 0, 5, 5, 5, 5, 2318651273890504226, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix18414
  | decide +kernel

theorem ok_root_9_10_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_9.v).add T4_10.v).add T5_3.v) T1_2 T2_1 T3_9 T4_10 T5_3 suffix13999 = some suffix18414 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_9 T4_10 T5_3 suffix14000 = some suffix18414
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14653)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14099)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14095)
            · exact ok_root_9_10_3_b0
            · exact ok_root_9_10_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14102)
            · exact ok_root_9_10_3_b2
            · exact ok_root_9_10_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14104)
            · exact ok_root_9_10_3_b4
            · exact ok_root_9_10_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14104)
            · exact ok_root_9_10_3_b6
            · exact ok_root_9_10_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14640)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14483)
            · exact ok_root_9_10_3_b8
            · exact ok_root_9_10_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14633)
            · exact ok_root_9_10_3_b10
            · exact ok_root_9_10_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14645)
            · exact ok_root_9_10_3_b12
            · exact ok_root_9_10_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14652)
            · exact ok_root_9_10_3_b14
            · exact ok_root_9_10_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15291)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15107)
            · exact ok_root_9_10_3_b16
            · exact ok_root_9_10_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15270)
            · exact ok_root_9_10_3_b18
            · exact ok_root_9_10_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15285)
            · exact ok_root_9_10_3_b20
            · exact ok_root_9_10_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15290)
            · exact ok_root_9_10_3_b22
            · exact ok_root_9_10_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17882)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16331)
            · exact ok_root_9_10_3_b24
            · exact ok_root_9_10_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17556)
            · exact ok_root_9_10_3_b26
            · exact ok_root_9_10_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18057)
            · exact ok_root_9_10_3_b28
            · exact ok_root_9_10_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18317)
            · exact ok_root_9_10_3_b30
            · exact ok_root_9_10_3_b31

theorem ok_root_9_10_4 : run_root_9_10 T5_4 suffix18414 = some suffix18427 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_4 ([0, 4239745436174259546, 3761660514648725578, 3664032145011120050, 4132354520158048950, 0, 3833265685128026266, 5, 3933053232594556506, 3762276841528760162, 5, 3583240451190167210, 3164106816317560882] ++ tail) = some tail from by
      intro tail
      rfl) suffix18427
  | decide +kernel

theorem ok_root_9_10_5 : run_root_9_10 T5_5 suffix18427 = some suffix18428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_5 ([4339018477567217942] ++ tail) = some tail from by
      intro tail
      rfl) suffix18428
  | decide +kernel

theorem ok_root_9_10_6 : run_root_9_10 T5_6 suffix18428 = some suffix18428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18428
  | decide +kernel

theorem ok_root_9_10_7 : run_root_9_10 T5_7 suffix18428 = some suffix18428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18428
  | decide +kernel

theorem ok_root_9_10_8 : run_root_9_10 T5_8 suffix18428 = some suffix18428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18428
  | decide +kernel

theorem ok_root_9_10_9 : run_root_9_10 T5_9 suffix18428 = some suffix18428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18428
  | decide +kernel

theorem ok_root_9_10_10 : run_root_9_10 T5_10 suffix18428 = some suffix18428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18428
  | decide +kernel

theorem ok_root_9_10_11 : run_root_9_10 T5_11 suffix18428 = some suffix18428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18428
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix13602 = some suffix18428 := by
  have h12 : allH [] run_root_9_10 suffix18428 = some suffix18428 := rfl
  have h11 := prepend (f := run_root_9_10) ok_root_9_10_11 h12
  have h10 := prepend (f := run_root_9_10) ok_root_9_10_10 h11
  have h9 := prepend (f := run_root_9_10) ok_root_9_10_9 h10
  have h8 := prepend (f := run_root_9_10) ok_root_9_10_8 h9
  have h7 := prepend (f := run_root_9_10) ok_root_9_10_7 h8
  have h6 := prepend (f := run_root_9_10) ok_root_9_10_6 h7
  have h5 := prepend (f := run_root_9_10) ok_root_9_10_5 h6
  have h4 := prepend (f := run_root_9_10) ok_root_9_10_4 h5
  have h3 := prepend (f := run_root_9_10) ok_root_9_10_3 h4
  have h2 := prepend (f := run_root_9_10) ok_root_9_10_2 h3
  have h1 := prepend (f := run_root_9_10) ok_root_9_10_1 h2
  have h0 := prepend (f := run_root_9_10) ok_root_9_10_0 h1
  exact h0

theorem ok_root_9_11 : run_root_9 T4_11 suffix18428 = some suffix18439 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([0, 5584829569388534, 0, 1086141332466384894, 2370480229417229314, 5197519048404942, 1720919718778379734, 447785716945420286, 1744254331969871846, 0, 2161735772752390962] ++ tail) = some tail from by
      intro tail
      rfl) suffix18439
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix13093 = some suffix18439 := by
  have h12 : allH [] run_root_9 suffix18439 = some suffix18439 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix18439 = some suffix18490 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([6837565794675410, 6741242395249306, 3816880681967949954, 9, 9, 0, 0, 3371392930241693426, 3208587032513028822, 3297090816159744006, 0, 9, 1903773605061333990, 0, 8176259983820962, 1134023106209412810, 197599838973810914, 1034803176801490946, 197467897511426402, 21, 341530309712860762, 21, 206263991049623506, 21, 0, 2083539358215565822, 0, 1750910701715838442, 1174599482851211218, 13, 1579703546972256034, 1079953521831671922, 13, 1264697864080585970, 368754216907945850, 1061921531421578930, 296582273534974042, 1025989491040008138, 0, 0, 0, 0, 0, 0, 0, 3184040965015231742, 3309087620088207810, 2831315097580739106, 0, 3465953046737983170, 4608103169305285994] ++ tail) = some tail from by
      intro tail
      rfl) suffix18490
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix18490 = some suffix18506 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([9, 6758074297657738, 13, 2866541170805229602, 9, 1235606046029727242, 0, 2092177121521300454, 0, 314192051530725858, 1966683261143988434, 1498203346764544618, 1079350989115522214, 13, 1124386985741208702, 3961365502407744042] ++ tail) = some tail from by
      intro tail
      rfl) suffix18506
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_2.v).add T2_1.v) T1_2 T2_1 L3 L4 L5 suffix0 = some suffix18506 := by
  have h12 : allH [] run_root suffix18506 = some suffix18506 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
