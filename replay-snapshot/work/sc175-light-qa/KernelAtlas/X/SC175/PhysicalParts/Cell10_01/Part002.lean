import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_01.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_2_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.l T4_2.r T5_4.l suffix2259 = some suffix2556 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.l T2_1.l T3_10.l T4_2.r T5_4.l suffix2260 = some suffix2556
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2280)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2268)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2261)
            · exact ok_root_10_2_4_b2_b0
            · exact ok_root_10_2_4_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2263)
            · exact ok_root_10_2_4_b2_b2
            · exact ok_root_10_2_4_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
            · exact ok_root_10_2_4_b2_b4
            · exact ok_root_10_2_4_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2267)
            · exact ok_root_10_2_4_b2_b6
            · exact ok_root_10_2_4_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2269)
            · exact ok_root_10_2_4_b2_b8
            · exact ok_root_10_2_4_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2275)
            · exact ok_root_10_2_4_b2_b10
            · exact ok_root_10_2_4_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2278)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2277)
            · exact ok_root_10_2_4_b2_b12
            · exact ok_root_10_2_4_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2279)
            · exact ok_root_10_2_4_b2_b14
            · exact ok_root_10_2_4_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2374)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2281)
            · exact ok_root_10_2_4_b2_b16
            · exact ok_root_10_2_4_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
            · exact ok_root_10_2_4_b2_b18
            · exact ok_root_10_2_4_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
            · exact ok_root_10_2_4_b2_b20
            · exact ok_root_10_2_4_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2349)
            · exact ok_root_10_2_4_b2_b22
            · exact ok_root_10_2_4_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
            · exact ok_root_10_2_4_b2_b24
            · exact ok_root_10_2_4_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2437)
            · exact ok_root_10_2_4_b2_b26
            · exact ok_root_10_2_4_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2471)
            · exact ok_root_10_2_4_b2_b28
            · exact ok_root_10_2_4_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2523)
            · exact ok_root_10_2_4_b2_b30
            · exact ok_root_10_2_4_b2_b31

theorem ok_root_10_2_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.l T4_2.r T5_4.r suffix2556 = some suffix2709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.l T4_2.r T5_4.r ([0, 3501588185330394994, 3538197077812487650, 1867405016703912066, 2480237450445121234, 13, 3565491783956890666, 719607644304824098, 2048283531400553842, 0, 4464725290756716362, 4392817230425970346, 4085687771056838914, 4094272835122371138, 4067814092839065762, 3841631168516594514, 1608673469193476942, 4103359293779089746, 3517416859350555098, 0, 4564217796002583986, 4447660869656433938, 9, 203, 203, 203, 203, 203, 4230273755806439362, 1051, 1051, 4365302785588074538, 4419196542125086666, 4582364238575687138, 4546229888599913858, 203, 13, 203, 203, 203, 4374336450565510970, 203, 203, 3897069427477173954, 1549677651313692670, 950267721645776030, 0, 9, 9, 1330145182840625726, 1343559225098000606, 203, 3093180303500411798, 1382251102996002378, 9, 9, 4176274968541772330, 3995867143992097058, 2347483026393303758, 2139957379246254494, 917267077272697826, 880886660340906666, 9, 9, 203, 1401604643006057042, 203, 203, 892842598978330190, 752993937176886390, 203, 1217207509949225666, 2235794708258260922, 0, 13, 13, 3778835877585754802, 1343317333281323682, 13, 203, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 0, 0, 848396362845416102, 668547047185353222, 536997078092344730, 789361384656764050, 901924987330546358, 5721833410641758, 275898250511854754, 573558038822923186, 717585266161682962, 6218650010889634, 105135298993994690, 5540677433088482, 0, 203, 1132193508126767206, 203, 203, 1026739394137781682, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 510274546795600766, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 0, 1181253717314676866, 203, 672338163039803850, 893199262424279198, 13, 203, 497027631383341358, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix2709
  | decide +kernel

theorem ok_root_10_2_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.r T4_2.l T5_4.l suffix2709 = some suffix2710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.r T4_2.l T5_4.l ([6890185315470878] ++ tail) = some tail from by
      intro tail
      rfl) suffix2710
  | decide +kernel

theorem ok_root_10_2_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.r T4_2.l T5_4.r suffix2710 = some suffix2711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.r T4_2.l T5_4.r ([6274339451272074] ++ tail) = some tail from by
      intro tail
      rfl) suffix2711
  | decide +kernel

theorem ok_root_10_2_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.r T4_2.r T5_4.l suffix2711 = some suffix2720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_1.l T3_10.r T4_2.r T5_4.l ([0, 1062469141173450802, 7302149205630854, 9, 1426547815138687834, 7948525181886054, 7407918214749246, 1017388417110064182, 170755753529670546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2720
  | decide +kernel

theorem ok_root_10_2_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.r T4_2.r T5_4.r suffix2720 = some suffix2727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_10.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_1.l T3_10.r T4_2.r T5_4.r ([0, 42777188293934302, 827424083783080626, 673791738552252698, 7038731810306738, 53037967819667834, 88552417360082946] ++ tail) = some tail from by
      intro tail
      rfl) suffix2727
  | decide +kernel

theorem ok_root_10_2_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.l T4_2.l T5_4.l suffix2727 = some suffix2728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.l T4_2.l T5_4.l ([394500371533274694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2728
  | decide +kernel

theorem ok_root_10_2_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.l T4_2.l T5_4.r suffix2728 = some suffix2729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.l T4_2.l T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2729
  | decide +kernel

theorem ok_root_10_2_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.l T4_2.r T5_4.l suffix2729 = some suffix2910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.l T4_2.r T5_4.l ([0, 3254672912761755690, 3029405219688912522, 3736975998290409074, 3565795369583965338, 1044719789389031858, 27021000871258034, 2165781565896689546, 1769596976307103162, 3466777596258162122, 1706863292646467226, 1152920676171170946, 651104330740407862, 0, 13, 790641216534350558, 13, 3906075812134131778, 13, 3590317848607595034, 695682994568588546, 203, 3879142158137038850, 3716968608316790922, 637224160859109926, 0, 4105034940037469866, 203, 4294529369168156058, 203, 4132610862835832402, 203, 4439458452632286354, 203, 5, 4105026161250145834, 5, 4285478198210204962, 4015455640003548722, 4078514968293545346, 4322237259177792658, 203, 3942456529831073778, 203, 4077863748679767826, 203, 3888562850511198298, 203, 4123251648388667138, 203, 5, 5, 5, 203, 3825547623037671442, 3870539716172453818, 4042151627962980058, 203, 0, 203, 203, 203, 203, 203, 203, 203, 13, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1043580773564882942, 7023278238735674, 0, 3048355379098584730, 80273140798467818, 3120465616550987114, 203, 1062847081425884978, 1706862094234617290, 3120589187054392826, 8417733033651494, 3183639341319865570, 3111634609739564050, 1571754139949368722, 3582995279806208522, 203, 1260179684550373374, 203, 504399937382878438, 552472385871482878, 1697854568503330922, 203, 615971635136376830, 8008414408167370, 706822167177797630, 203, 48500464061169662, 630031648117571582, 8711405365456874, 0, 203, 203, 203, 203, 7845608712469850, 203, 203, 203, 165568855862655706, 203, 203, 203, 21, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 7682533912428022, 203, 203, 203, 3064747020653697338, 2938497006902974586, 1048493903654689154, 0, 4268141407618847502, 5, 4095886969245013554, 203, 3861567778691487498, 3906595090541319802, 203, 203, 4015121354633254282, 584543569033829734, 7506432691194506, 1787928472635652658, 0, 3093840465742889558, 203, 7841469801421754, 34542255147391478, 203, 203, 21, 21, 8412652637256666, 203, 8597994010306942, 84719567872092134, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2910
  | decide +kernel

theorem ok_root_10_2_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.l T4_2.r T5_4.r suffix2910 = some suffix2957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.l.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.l T4_2.r T5_4.r ([0, 1161822493622584086, 0, 13, 0, 203, 203, 203, 203, 203, 203, 203, 203, 13, 0, 389227113793211114, 21, 0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 7533515817595686, 0, 203, 0, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix2957
  | decide +kernel

theorem ok_root_10_2_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.r T4_2.l T5_4.l suffix2957 = some suffix2958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_2.l.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.r T4_2.l T5_4.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2958
  | decide +kernel

theorem ok_root_10_2_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.r T4_2.l T5_4.r suffix2958 = some suffix2958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_2.l.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.r T4_2.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2958
  | decide +kernel

theorem ok_root_10_2_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.r T4_2.r T5_4.l suffix2958 = some suffix2965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_2.r.v).add T5_4.l.v) T1_10.l T2_1.r T3_10.r T4_2.r T5_4.l ([0, 7830062194715662, 21, 18011401158401002, 8309629074758106, 8608636317125210, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2965
  | decide +kernel

theorem ok_root_10_2_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.r T4_2.r T5_4.r suffix2965 = some suffix2977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_10.r.v).add T4_2.r.v).add T5_4.r.v) T1_10.l T2_1.r T3_10.r T4_2.r T5_4.r ([0, 21, 0, 21, 21, 203, 203, 21, 203, 203, 7505191112456026, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2977
  | decide +kernel

theorem ok_root_10_2_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.l T4_2.l T5_4.l suffix2977 = some suffix2984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_2.l.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.l T4_2.l T5_4.l ([0, 3472282891633860222, 3161534405794192710, 2053648073046568694, 3243197410687589662, 3170541841540021630, 1477187372764901302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2984
  | decide +kernel

theorem ok_root_10_2_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_1.l T3_10.l T4_2.l T5_4.r suffix2984 = some suffix2985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_2.l.v).add T5_4.r.v) T1_10.r T2_1.l T3_10.l T4_2.l T5_4.r ([774627402186092410] ++ tail) = some tail from by
      intro tail
      rfl) suffix2985
  | decide +kernel

theorem ok_root_10_2_4_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.l suffix2986 = some suffix2987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.l ([3698219512382889262] ++ tail) = some tail from by
      intro tail
      rfl) suffix2987
  | decide +kernel

theorem ok_root_10_2_4_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.r suffix2987 = some suffix2988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.r ([3760619237043871110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2988
  | decide +kernel

theorem ok_root_10_2_4_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.l suffix2988 = some suffix2989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.l ([3933123737074801634] ++ tail) = some tail from by
      intro tail
      rfl) suffix2989
  | decide +kernel

theorem ok_root_10_2_4_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.r suffix2989 = some suffix3022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.r ([0, 1175, 1051, 1175, 1051, 1175, 1175, 1175, 1051, 203, 203, 203, 203, 203, 203, 203, 203, 1175, 1051, 1051, 1051, 1175, 1051, 1175, 1051, 1175, 1051, 1175, 203, 1175, 1175, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix3022
  | decide +kernel

theorem ok_root_10_2_4_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.l suffix3022 = some suffix3023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.l ([2793039018501054462] ++ tail) = some tail from by
      intro tail
      rfl) suffix3023
  | decide +kernel

theorem ok_root_10_2_4_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.r suffix3023 = some suffix3036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.r ([0, 1175, 1175, 1175, 2639116093738790294, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix3036
  | decide +kernel

theorem ok_root_10_2_4_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.l suffix3036 = some suffix3037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.l ([3473993248455434238] ++ tail) = some tail from by
      intro tail
      rfl) suffix3037
  | decide +kernel

theorem ok_root_10_2_4_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.r suffix3037 = some suffix3069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.r ([0, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 203, 203, 203, 1175, 1175, 1175, 203, 1175, 1175, 1175, 1051, 1175, 1175, 1175, 1175, 1175, 1175, 203, 1175, 1175, 1175, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix3069
  | decide +kernel

theorem ok_root_10_2_4_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.l suffix3069 = some suffix3070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.l ([3473413300761402374] ++ tail) = some tail from by
      intro tail
      rfl) suffix3070
  | decide +kernel

theorem ok_root_10_2_4_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.r suffix3070 = some suffix3071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.r ([1423700146520690686] ++ tail) = some tail from by
      intro tail
      rfl) suffix3071
  | decide +kernel

theorem ok_root_10_2_4_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.l suffix3071 = some suffix3104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.l ([0, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 203, 1175, 1175, 1175, 203, 1175, 1175, 1175, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix3104
  | decide +kernel

theorem ok_root_10_2_4_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.r suffix3104 = some suffix3137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1175, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix3137
  | decide +kernel

theorem ok_root_10_2_4_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.l suffix3137 = some suffix3140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.l ([0, 1175, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix3140
  | decide +kernel

theorem ok_root_10_2_4_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.r suffix3140 = some suffix3160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.r ([0, 1175, 2621101746861079958, 1175, 1175, 1175, 1175, 2675144976858021374, 2567058611579493782, 1175, 559703758634004478, 1175, 528525302433583102, 1175, 1175, 1175, 1175, 1175, 1175, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix3160
  | decide +kernel

theorem ok_root_10_2_4_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.l suffix3160 = some suffix3183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.l ([0, 1175, 1175, 1175, 203, 1175, 1175, 1175, 1175, 203, 1175, 203, 1175, 1175, 203, 1175, 1175, 1175, 1175, 1175, 1175, 203, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix3183
  | decide +kernel

theorem ok_root_10_2_4_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.r suffix3183 = some suffix3216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.r ([0, 203, 203, 203, 203, 1175, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1175, 203, 203, 203, 1175, 1175, 203, 203, 203, 203, 203, 203, 1175, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix3216
  | decide +kernel

theorem ok_root_10_2_4_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.l suffix3216 = some suffix3217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.l ([3598436431988530718] ++ tail) = some tail from by
      intro tail
      rfl) suffix3217
  | decide +kernel

theorem ok_root_10_2_4_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.r suffix3217 = some suffix3218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.l T5_4.l.r ([3314656767380036902] ++ tail) = some tail from by
      intro tail
      rfl) suffix3218
  | decide +kernel

theorem ok_root_10_2_4_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.l suffix3218 = some suffix3219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.l ([3734318596617149654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3219
  | decide +kernel

theorem ok_root_10_2_4_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.r suffix3219 = some suffix3220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.l T4_2.r.r T5_4.l.r ([3796797421690821918] ++ tail) = some tail from by
      intro tail
      rfl) suffix3220
  | decide +kernel

theorem ok_root_10_2_4_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.l suffix3220 = some suffix3220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3220
  | decide +kernel

theorem ok_root_10_2_4_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.r suffix3220 = some suffix3221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.l T5_4.l.r ([2522022417154895446] ++ tail) = some tail from by
      intro tail
      rfl) suffix3221
  | decide +kernel

theorem ok_root_10_2_4_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.l suffix3221 = some suffix3222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.l ([3216210137623240702] ++ tail) = some tail from by
      intro tail
      rfl) suffix3222
  | decide +kernel

theorem ok_root_10_2_4_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.r suffix3222 = some suffix3238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.l T3_10.l.r T4_2.r.r T5_4.l.r ([0, 1175, 1175, 1051, 1175, 1175, 1175, 1175, 1051, 1175, 1175, 1175, 1175, 1175, 1051, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix3238
  | decide +kernel

theorem ok_root_10_2_4_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.l suffix3238 = some suffix3239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.l ([3441311788006644966] ++ tail) = some tail from by
      intro tail
      rfl) suffix3239
  | decide +kernel

theorem ok_root_10_2_4_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.r suffix3239 = some suffix3240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.l T5_4.l.r ([3422743347582786894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3240
  | decide +kernel

theorem ok_root_10_2_4_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.l suffix3240 = some suffix3241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.l ([3590502424315436010] ++ tail) = some tail from by
      intro tail
      rfl) suffix3241
  | decide +kernel

theorem ok_root_10_2_4_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.r suffix3241 = some suffix3242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.l T4_2.r.r T5_4.l.r ([3626082771123837958] ++ tail) = some tail from by
      intro tail
      rfl) suffix3242
  | decide +kernel

theorem ok_root_10_2_4_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.l suffix3242 = some suffix3242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3242
  | decide +kernel

theorem ok_root_10_2_4_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.r suffix3242 = some suffix3243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.l T5_4.l.r ([2323864076781039286] ++ tail) = some tail from by
      intro tail
      rfl) suffix3243
  | decide +kernel

theorem ok_root_10_2_4_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.l suffix3243 = some suffix3244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.l ([3126243810154446846] ++ tail) = some tail from by
      intro tail
      rfl) suffix3244
  | decide +kernel

theorem ok_root_10_2_4_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.r suffix3244 = some suffix3271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.l.r T3_10.l.r T4_2.r.r T5_4.l.r ([0, 1175, 1175, 1175, 203, 1175, 1175, 1175, 1175, 1175, 203, 203, 1175, 1175, 1175, 203, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix3271
  | decide +kernel

theorem ok_root_10_2_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.l.v).add T4_2.r.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.l T4_2.r T5_4.l suffix2985 = some suffix3271 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.l T3_10.l T4_2.r T5_4.l suffix2986 = some suffix3271
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3069)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2988)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2987)
            · exact ok_root_10_2_4_b18_b0
            · exact ok_root_10_2_4_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2989)
            · exact ok_root_10_2_4_b18_b2
            · exact ok_root_10_2_4_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3023)
            · exact ok_root_10_2_4_b18_b4
            · exact ok_root_10_2_4_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3037)
            · exact ok_root_10_2_4_b18_b6
            · exact ok_root_10_2_4_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3070)
            · exact ok_root_10_2_4_b18_b8
            · exact ok_root_10_2_4_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
            · exact ok_root_10_2_4_b18_b10
            · exact ok_root_10_2_4_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3140)
            · exact ok_root_10_2_4_b18_b12
            · exact ok_root_10_2_4_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
            · exact ok_root_10_2_4_b18_b14
            · exact ok_root_10_2_4_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3238)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3218)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
            · exact ok_root_10_2_4_b18_b16
            · exact ok_root_10_2_4_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3219)
            · exact ok_root_10_2_4_b18_b18
            · exact ok_root_10_2_4_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3220)
            · exact ok_root_10_2_4_b18_b20
            · exact ok_root_10_2_4_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3222)
            · exact ok_root_10_2_4_b18_b22
            · exact ok_root_10_2_4_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3242)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3239)
            · exact ok_root_10_2_4_b18_b24
            · exact ok_root_10_2_4_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3241)
            · exact ok_root_10_2_4_b18_b26
            · exact ok_root_10_2_4_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3242)
            · exact ok_root_10_2_4_b18_b28
            · exact ok_root_10_2_4_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
            · exact ok_root_10_2_4_b18_b30
            · exact ok_root_10_2_4_b18_b31

theorem ok_root_10_2_4_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.r.l suffix3272 = some suffix3273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.r.l ([3404729167597124678] ++ tail) = some tail from by
      intro tail
      rfl) suffix3273
  | decide +kernel

theorem ok_root_10_2_4_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.r.r suffix3273 = some suffix3274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.l T5_4.r.r ([3044441012934200106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3274
  | decide +kernel

theorem ok_root_10_2_4_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.r.l suffix3274 = some suffix3307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.r.l ([0, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 203, 1051, 203, 1051, 203, 203, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 1051, 203, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix3307
  | decide +kernel

theorem ok_root_10_2_4_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.r.r suffix3307 = some suffix3317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.l T4_2.r.r T5_4.r.r ([0, 1051, 1051, 4058094504874351002, 1051, 1051, 1051, 1051, 1051, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix3317
  | decide +kernel

theorem ok_root_10_2_4_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.r.l suffix3317 = some suffix3318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.r.l ([1252140563346870270] ++ tail) = some tail from by
      intro tail
      rfl) suffix3318
  | decide +kernel

theorem ok_root_10_2_4_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.r.r suffix3318 = some suffix3319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.l T5_4.r.r ([1882511630653549654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3319
  | decide +kernel

theorem ok_root_10_2_4_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.r.l suffix3319 = some suffix3352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.r.l ([0, 1175, 1963577899234467006, 1051, 1051, 1702772830215688190, 1459174392745828058, 1175, 1095678275570630414, 1175, 1477444557139958894, 203, 203, 1175, 711577464495964058, 203, 1320024895257017678, 1051, 1051, 1051, 1051, 1175, 17, 1175, 1051, 1175, 1051, 203, 1051, 1175, 1648323497298136702, 1175, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix3352
  | decide +kernel

theorem ok_root_10_2_4_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.r.r suffix3352 = some suffix3371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.l.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.l T3_10.l.r T4_2.r.r T5_4.r.r ([0, 17, 1051, 1023282298914602246, 1459575294521924198, 1051, 1711965989633918978, 833350645539122318, 1175742964030851890, 708457133623998938, 1051, 1051, 1051, 1051, 1051, 1051, 1585273179841269214, 1051, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix3371
  | decide +kernel

theorem ok_root_10_2_4_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.r.l suffix3371 = some suffix3372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.r.l ([3431751049088752654] ++ tail) = some tail from by
      intro tail
      rfl) suffix3372
  | decide +kernel

theorem ok_root_10_2_4_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.r.r suffix3372 = some suffix3373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.l T5_4.r.r ([2981390846035647170] ++ tail) = some tail from by
      intro tail
      rfl) suffix3373
  | decide +kernel

theorem ok_root_10_2_4_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.r.l suffix3373 = some suffix3406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.r.l ([0, 203, 4031785270150961282, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1051, 1051, 203, 203, 203, 1051, 203, 203, 203, 3869400425379666290, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix3406
  | decide +kernel

theorem ok_root_10_2_4_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.r.r suffix3406 = some suffix3421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.l.v).add T4_2.r.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.l T4_2.r.r T5_4.r.r ([0, 1051, 4040282425069148426, 203, 13, 203, 1051, 1051, 1051, 1051, 1051, 1051, 3778659921608841866, 203, 1051] ++ tail) = some tail from by
      intro tail
      rfl) suffix3421
  | decide +kernel

theorem ok_root_10_2_4_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.r.l suffix3421 = some suffix3422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.r.l ([275220673018523646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3422
  | decide +kernel

theorem ok_root_10_2_4_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.r.r suffix3422 = some suffix3423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.l T5_4.r.r ([491428918920899534] ++ tail) = some tail from by
      intro tail
      rfl) suffix3423
  | decide +kernel

theorem ok_root_10_2_4_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.r.l suffix3423 = some suffix3456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.l.r.v).add T3_10.l.r.v).add T4_2.r.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.l.r T3_10.l.r T4_2.r.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 347410486556151362, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1193462595875593710, 203, 203, 1175, 666708075350659070, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix3456
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
