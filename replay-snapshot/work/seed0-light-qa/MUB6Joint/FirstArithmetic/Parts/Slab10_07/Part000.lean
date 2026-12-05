import MUB6Joint.FirstArithmetic.Parts.Slab10_07.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_10.v).add T2_7.v).add v.v) T1_10 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 2100137585188925318, 2505303221390946246, 2181378299990077070, 933324151793796590, 0, 3039934432450576070, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix9 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2180274390509534902, 0, 0, 17, 0, 17, 0, 0, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix19 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([5, 2884063797465577470, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix23 = some suffix25 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([5, 4608353370299377390] ++ tail) = some tail from by
      intro tail
      rfl) suffix25
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix25 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([4609238279099888826] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix26 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4608859299990905538, 3548295553008599726, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

noncomputable def run_root_6 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_7.v).add T3_6.v).add v.v) T1_10 T2_7 T3_6 v L5

theorem ok_root_6_0 : run_root_6 T4_0 suffix29 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_6_1 : run_root_6 T4_1 suffix29 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_6_2 : run_root_6 T4_2 suffix29 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_6_3 : run_root_6 T4_3 suffix29 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_6_4 : run_root_6 T4_4 suffix29 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_6_5 : run_root_6 T4_5 suffix29 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_6_6 : run_root_6 T4_6 suffix29 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_6_7 : run_root_6 T4_7 suffix29 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_6_8 : run_root_6 T4_8 suffix29 = some suffix69 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_8 ([0, 3308729562139370978, 0, 13, 21, 13, 13, 13, 13, 4447014367823627306, 4590096015464371514, 4608313188078355562, 13, 13, 4375071123623134586, 13, 3834647964079638434, 0, 4607768371024597822, 4608093942690054846, 4607969753149273778, 21, 4608669532979045434, 4104556078541531066, 0, 4608457980103591434, 4608277892175078938, 0, 2984655106419263138, 0, 0, 13, 13, 2649638311726389866, 13, 4167782394347517266, 3054228499729479882, 4085499342733596362, 0, 4454144713213080610] ++ tail) = some tail from by
      intro tail
      rfl) suffix69
  | decide +kernel

noncomputable def run_root_6_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_6.v).add T4_9.v).add v.v) T1_10 T2_7 T3_6 T4_9 v

theorem ok_root_6_9_0 : run_root_6_9 T5_0 suffix69 = some suffix252 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_0 ([0, 3444193792316786138, 21, 0, 13, 21, 21, 21, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 21, 13, 21, 13, 13, 13, 13, 13, 13, 13, 21, 13, 13, 13, 13, 4366301418518996770, 0, 13, 21, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 21, 21, 21, 21, 4421703608611211882, 4610705508944390338, 4125293681287166802, 4548631995089123850, 13, 21, 21, 21, 13, 13, 13, 21, 4610349018873985218, 13, 21, 21, 13, 13, 13, 21, 21, 21, 21, 21, 0, 13, 21, 21, 21, 4374226698006451714, 4608449269394785466, 4609601376042419994, 4609575374695900634, 13, 21, 21, 21, 13, 13, 13, 13, 21, 21, 21, 21, 4608431899977077842, 21, 4609610824643437938, 21, 21, 21, 21, 21, 13, 21, 4609390269315553138, 21, 4609355447229392258, 0, 21, 21, 21, 21, 4610925616493594778, 4610679609964742434, 4152271723469593034, 21, 21, 21, 21, 21, 4385160239773985258, 21, 4205795292380531394, 21, 21, 21, 21, 21, 4610820655814657746, 21, 4007840322721933378, 21, 21, 21, 4610428525225674906, 21, 4025458330110331234, 21, 4610252897103537970, 21, 13, 13, 4114777136821291666, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4611511071659530650, 4610305862840670442, 3227427273907169546, 3618994151252674538, 3781774647219858306, 21, 0, 4609369696271291046, 21, 4610464761981495002, 21, 4609161579771906050, 21, 4610252646256052690, 21, 21, 21, 21, 4610050304285156434, 4228037703940892174, 4610051544321767426, 4006277329812064698, 3925221333543200738, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix252
  | decide +kernel

theorem ok_root_6_9_1 : run_root_6_9 T5_1 suffix252 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_1 ([0, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_6_9_2 : run_root_6_9 T5_2 suffix257 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_6_9_3 : run_root_6_9 T5_3 suffix257 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_6_9_4 : run_root_6_9 T5_4 suffix257 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_6_9_5 : run_root_6_9 T5_5 suffix257 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_6_9_6 : run_root_6_9 T5_6 suffix257 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_6_9_7 : run_root_6_9 T5_7 suffix257 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_6_9_8 : run_root_6_9 T5_8 suffix257 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_6_9_9 : run_root_6_9 T5_9 suffix257 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_6_9_10 : run_root_6_9 T5_10 suffix257 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_6_9_11 : run_root_6_9 T5_11 suffix257 = some suffix400 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_9 T5_11 ([0, 3183521574341740378, 0, 1043278776525160446, 1624767591004720670, 1839880650068868150, 0, 3254686364887702026, 3628265232426158162, 3192283177752619922, 3926378018018257434, 2055343582142791662, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3952348482835057026, 13, 3144840756531214890, 13, 3235950687106780122, 3645769457506798122, 13, 13, 13, 13, 13, 13, 13, 13, 2417787135607336694, 0, 13, 13, 3602418761717025762, 13, 3111041767527190206, 13, 3057817501289111246, 3656919027957726718, 13, 13, 13, 13, 13, 3935253730448190090, 4583929951373363594, 3467108939497974418, 3998797221835827722, 3345449150410919398, 3980456397717023806, 2976436594108869806, 3602788378011941990, 13, 13, 13, 13, 13, 3228233033272159454, 3791419957218839750, 13, 13, 3610427424027089042, 4339974710204896898, 4007390884460316826, 2929697759269018610, 0, 4239646473575978786, 4464852843575612930, 4574003560306833458, 4609944543120295650, 3617533999057844458, 3986908333683005298, 3816985406989490890, 4222300577975937226, 13, 13, 13, 13, 13, 13, 3654600733974977306, 13, 4608950773697402242, 4609012467089568930, 4456866762540201650, 4609945118411064714, 4004835208569288474, 4608242491550774618, 4195314764726384778, 4609636997541263034, 13, 4609733479519024970, 3941846042722433218, 4212097110582802330, 4249102272262093370, 4429246258002442418, 2597294550714510266, 0, 3808986442179692818, 4475747455952234498, 3845472975337490650, 3336161275043580738, 4169634511016872538, 3003221075318885146, 3503393029372545682, 9, 4484397872274180442, 9, 3547456056641383410, 4160068218815859530, 9, 3629097457882614586, 9, 4295428120227710674, 3399023056338086250, 4052268959081302098, 9, 3476134289284319538, 9, 3511331082419743314, 4087923333736827306, 9, 3672667909608344210, 3862830712002964702, 3200847346834812054, 0, 3136504141127809202, 4609021987903821314, 3484336757697399002, 4311644980435719178] ++ tail) = some tail from by
      intro tail
      rfl) suffix400
  | decide +kernel

theorem ok_root_6_9 : run_root_6 T4_9 suffix69 = some suffix400 := by
  have h12 : allH [] run_root_6_9 suffix400 = some suffix400 := rfl
  have h11 := prepend (f := run_root_6_9) ok_root_6_9_11 h12
  have h10 := prepend (f := run_root_6_9) ok_root_6_9_10 h11
  have h9 := prepend (f := run_root_6_9) ok_root_6_9_9 h10
  have h8 := prepend (f := run_root_6_9) ok_root_6_9_8 h9
  have h7 := prepend (f := run_root_6_9) ok_root_6_9_7 h8
  have h6 := prepend (f := run_root_6_9) ok_root_6_9_6 h7
  have h5 := prepend (f := run_root_6_9) ok_root_6_9_5 h6
  have h4 := prepend (f := run_root_6_9) ok_root_6_9_4 h5
  have h3 := prepend (f := run_root_6_9) ok_root_6_9_3 h4
  have h2 := prepend (f := run_root_6_9) ok_root_6_9_2 h3
  have h1 := prepend (f := run_root_6_9) ok_root_6_9_1 h2
  have h0 := prepend (f := run_root_6_9) ok_root_6_9_0 h1
  exact h0

theorem ok_root_6_10 : run_root_6 T4_10 suffix400 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_10 ([4161309889438734398, 4610913973293372766, 2552707309803596366] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_6_11 : run_root_6 T4_11 suffix403 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix29 = some suffix403 := by
  have h12 : allH [] run_root_6 suffix403 = some suffix403 := rfl
  have h11 := prepend (f := run_root_6) ok_root_6_11 h12
  have h10 := prepend (f := run_root_6) ok_root_6_10 h11
  have h9 := prepend (f := run_root_6) ok_root_6_9 h10
  have h8 := prepend (f := run_root_6) ok_root_6_8 h9
  have h7 := prepend (f := run_root_6) ok_root_6_7 h8
  have h6 := prepend (f := run_root_6) ok_root_6_6 h7
  have h5 := prepend (f := run_root_6) ok_root_6_5 h6
  have h4 := prepend (f := run_root_6) ok_root_6_4 h5
  have h3 := prepend (f := run_root_6) ok_root_6_3 h4
  have h2 := prepend (f := run_root_6) ok_root_6_2 h3
  have h1 := prepend (f := run_root_6) ok_root_6_1 h2
  have h0 := prepend (f := run_root_6) ok_root_6_0 h1
  exact h0

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_10.v).add T2_7.v).add T3_7.v).add v.v) T1_10 T2_7 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix403 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix403 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix403 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix403 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix403 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix403 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix403 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix403 = some suffix405 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([1636188475972990250, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix405
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix405 = some suffix532 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([0, 0, 13, 13, 13, 17, 3976683546813024042, 4607310683055793570, 2864295405219817682, 3634410804178298770, 13, 13, 13, 13, 0, 4607654164315571426, 13, 13, 1595260585851485138, 13, 4284313035560216634, 3413735400754432002, 0, 17, 3814554994824078786, 4391015601387709546, 17, 3017418384849102714, 3553346594623850114, 4147820383484164082, 4607187434125297314, 17, 3760511472978503634, 3724483663382906042, 4156829090481668982, 17, 17, 3125505145013175954, 3508311001838110138, 3931648507298027218, 4291936314622649770, 17, 3634411241531418370, 0, 4607399584306848662, 4039735311555757442, 4607398892637062570, 21, 4111792286980294362, 4327965258135348730, 1, 3877606102722200778, 21, 3922641583482611242, 4138814434424759642, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 3449764301305488954, 3508310658290976538, 3796541034526418522, 17, 0, 13, 13, 13, 4607433896376871050, 0, 17, 0, 17, 3904626910162290458, 17, 17, 13, 13, 0, 4608049305287296722, 4607698539527251498, 4607680290245125914, 4607988368421086506, 4607407916161501058, 4608041174897067490, 0, 0, 4791829014731902, 0, 1189174695623130614, 2729827894807337690, 1936553803905743506, 3017417178022738146, 17, 17, 13, 1640240435366459934, 0, 17, 2513015363192985698, 3170540539815851802, 17, 17, 17, 17, 3296641913187349994, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix532
  | decide +kernel

noncomputable def run_root_7_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_7.v).add T4_9.v).add v.v) T1_10 T2_7 T3_7 T4_9 v

theorem ok_root_7_9_0_b0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.l T3_7.l.l T4_9.l.l T5_0.l.l suffix534 = some suffix558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.l T3_7.l.l T4_9.l.l T5_0.l.l ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2631, 3942628802279524778, 13, 13, 1820782536718299134, 2730641860632280334, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix558
  | decide +kernel

theorem ok_root_7_9_0_b0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.l T3_7.l.l T4_9.l.l T5_0.l.r suffix558 = some suffix559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.l T3_7.l.l T4_9.l.l T5_0.l.r ([4302837607803685106] ++ tail) = some tail from by
      intro tail
      rfl) suffix559
  | decide +kernel

theorem ok_root_7_9_0_b0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.l T3_7.l.l T4_9.l.r T5_0.l.l suffix559 = some suffix583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.l T3_7.l.l T4_9.l.r T5_0.l.l ([0, 13, 13, 3066490630826892734, 1903545833710764030, 13, 13, 13, 3611152433323359822, 4232561367443315682, 3192908272508083542, 3467302497889033058, 1903730714562584574, 2597144513113758974, 2129470058680819142, 5, 13, 13, 3809812192967786294, 13, 13, 13, 2597896117987762174, 3147405486928699142] ++ tail) = some tail from by
      intro tail
      rfl) suffix583
  | decide +kernel

theorem ok_root_7_9_0_b0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.l T3_7.l.l T4_9.l.r T5_0.l.r suffix583 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.l T3_7.l.l T4_9.l.r T5_0.l.r ([4457156357673458506] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_7_9_0_b0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.l T3_7.l.r T4_9.l.l T5_0.l.l suffix584 = some suffix585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.l T3_7.l.r T4_9.l.l T5_0.l.l ([2406250419464556326] ++ tail) = some tail from by
      intro tail
      rfl) suffix585
  | decide +kernel

theorem ok_root_7_9_0_b0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.l T3_7.l.r T4_9.l.l T5_0.l.r suffix585 = some suffix585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.l T3_7.l.r T4_9.l.l T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix585
  | decide +kernel

theorem ok_root_7_9_0_b0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.l T3_7.l.r T4_9.l.r T5_0.l.l suffix585 = some suffix586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.l T3_7.l.r T4_9.l.r T5_0.l.l ([2335891380557062046] ++ tail) = some tail from by
      intro tail
      rfl) suffix586
  | decide +kernel

theorem ok_root_7_9_0_b0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.l T3_7.l.r T4_9.l.r T5_0.l.r suffix586 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.l T3_7.l.r T4_9.l.r T5_0.l.r ([3263351630791187510] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_9_0_b0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.r T3_7.l.l T4_9.l.l T5_0.l.l suffix587 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.r T3_7.l.l T4_9.l.l T5_0.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_7_9_0_b0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.r T3_7.l.l T4_9.l.l T5_0.l.r suffix588 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.r T3_7.l.l T4_9.l.l T5_0.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_9_0_b0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.r T3_7.l.l T4_9.l.r T5_0.l.l suffix589 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.r T3_7.l.l T4_9.l.r T5_0.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_7_9_0_b0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.r T3_7.l.l T4_9.l.r T5_0.l.r suffix590 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.r T3_7.l.l T4_9.l.r T5_0.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_7_9_0_b0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.r T3_7.l.r T4_9.l.l T5_0.l.l suffix591 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.r T3_7.l.r T4_9.l.l T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_7_9_0_b0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.r T3_7.l.r T4_9.l.l T5_0.l.r suffix591 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.r T3_7.l.r T4_9.l.l T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_7_9_0_b0_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.r T3_7.l.r T4_9.l.r T5_0.l.l suffix591 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.l T2_7.l.r T3_7.l.r T4_9.l.r T5_0.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_7_9_0_b0_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.r T3_7.l.r T4_9.l.r T5_0.l.r suffix592 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.l.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.l T2_7.l.r T3_7.l.r T4_9.l.r T5_0.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_7_9_0_b0_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.l T3_7.l.l T4_9.l.l T5_0.l.l suffix592 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.l T3_7.l.l T4_9.l.l T5_0.l.l ([0, 3751925107786012626, 4373325099691902434, 2631, 2631, 2467977672264682010, 3044482508296595538, 2631, 2631, 13, 13, 13, 13, 13, 13, 2820563991635021038, 13, 4544136506792260898, 4607600799104783318, 2631, 2631, 2651, 3449762850374731322, 2651, 2655, 4031341797861668810, 4409600186355521138, 4167580083695999274, 4554889651993495466, 3233589204289689978, 3670438394136467458, 2675, 2675] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_7_9_0_b0_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.l T3_7.l.l T4_9.l.l T5_0.l.r suffix625 = some suffix657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.l T3_7.l.l T4_9.l.l T5_0.l.r ([0, 4607688674697028682, 4607909152497427270, 4609188605281592786, 21, 3463493513329657506, 3960045926642858074, 4374509570626762258, 13, 21, 13, 21, 13, 13, 13, 13, 4607882729406243558, 21, 4609215504217523242, 21, 3931648208297985130, 4345997292795388590, 4608441509489833242, 4608697137235645358, 4607802808323978538, 21, 21, 21, 4039733735580554890, 4345978819646833930, 4419482598050077150, 4608432141516932674] ++ tail) = some tail from by
      intro tail
      rfl) suffix657
  | decide +kernel

theorem ok_root_7_9_0_b0_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.l T3_7.l.l T4_9.l.r T5_0.l.l suffix657 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.l T3_7.l.l T4_9.l.r T5_0.l.l ([0, 2631, 4611013655692351922, 3373193312424131606, 3746833735127931506, 2631, 2631, 2237802963244424542, 2669902194286795650, 3844596343446170670, 4249902718104824498, 3836799147148619134, 4566645808980073654, 2849142539688546302, 3511189234542194174, 2760342526497341438, 3363895082452262574, 2631, 2631, 3593852445149149794, 4044229923181893866, 2675, 2631, 2535339862895107238, 2940355872162847394, 4511366581961616186, 4610287711106771242, 3710373533501008714, 4422284991540476562, 2675, 2631, 3057721152287456966, 3737984362407370158] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_7_9_0_b0_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.l T3_7.l.l T4_9.l.r T5_0.l.r suffix690 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.l T3_7.l.l T4_9.l.r T5_0.l.r ([0, 4610679894270236562, 21, 3863602007902263538, 3263668891217303994, 4610173199514429770, 21, 21, 21, 4195780358736141398, 4610076726947486274, 3593235882615774270, 4610574791756961202, 21, 21, 5, 3763718189251303410, 3871646482780132994, 3192311169666783530, 21, 21, 21, 21, 4397915113751845766, 4610033270007576594, 3980835862840613706, 4025537891546438010] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_7_9_0_b0_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.l T3_7.l.r T4_9.l.l T5_0.l.l suffix717 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.l T3_7.l.r T4_9.l.l T5_0.l.l ([0, 1351252919556975482, 1900832906073491962, 600040324619054894, 1505435450843462830, 5763807344545422, 13, 13, 1378871573056073726, 2063216054642741078, 1783431563898989018, 2269820366788929650, 2675, 2655, 17, 1387300030316145138, 5372578857602630, 789166039812275294, 2188754821282167482, 2603085995757726082, 2675, 2675, 17, 17, 374200515797610494, 1067816388331818590] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_7_9_0_b0_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.l T3_7.l.r T4_9.l.l T5_0.l.r suffix743 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.l T3_7.l.r T4_9.l.l T5_0.l.r ([0, 2199130711335107234, 13, 13, 2729258060825585402, 2667219422896863410, 3216812783941465778, 1442333207214840482, 2990395671228115010, 3341676665618450162, 3369005220659604258, 3851154787564398738, 17, 1766076778152299590, 2324681693548485234] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_7_9_0_b0_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.l T3_7.l.r T4_9.l.r T5_0.l.l suffix758 = some suffix783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.l T3_7.l.r T4_9.l.r T5_0.l.l ([0, 709899702665019390, 1606072022327106854, 1345633253217803758, 5, 6995611782233982, 1461612763885498366, 2011157166966726654, 1, 2129302666768031446, 2671, 2655, 1489915781406793094, 2030171686275390386, 6960667760541542, 799664493696130414, 701421084288753198, 5, 2675, 2675, 1760210098703425534, 2327681132608364158, 574123030218895358, 934481257864585214, 1327438337383866070] ++ tail) = some tail from by
      intro tail
      rfl) suffix783
  | decide +kernel

theorem ok_root_7_9_0_b0_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.l T3_7.l.r T4_9.l.r T5_0.l.r suffix783 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.l.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.l T3_7.l.r T4_9.l.r T5_0.l.r ([0, 5, 2686749948027870798, 5, 5, 2452740213684836866, 5, 3146161193236831582, 3465864458474101346, 2750790859669642294, 1605605606423535174, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel

theorem ok_root_7_9_0_b0_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.r T3_7.l.l T4_9.l.l T5_0.l.l suffix796 = some suffix797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.r T3_7.l.l T4_9.l.l T5_0.l.l ([3762194545277119122] ++ tail) = some tail from by
      intro tail
      rfl) suffix797
  | decide +kernel

theorem ok_root_7_9_0_b0_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.r T3_7.l.l T4_9.l.l T5_0.l.r suffix797 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.r T3_7.l.l T4_9.l.l T5_0.l.r ([4230533722511919378] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_7_9_0_b0_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.r T3_7.l.l T4_9.l.r T5_0.l.l suffix798 = some suffix822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.r T3_7.l.l T4_9.l.r T5_0.l.l ([0, 13, 13, 13, 13, 13, 13, 1, 13, 13, 13, 4033466052417104714, 13, 3818089926010883042, 4439814917739817858, 3425251404664024470, 3763012581013564430, 3354377425346244270, 4079764287475912342, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix822
  | decide +kernel

theorem ok_root_7_9_0_b0_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.r T3_7.l.l T4_9.l.r T5_0.l.r suffix822 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.r T3_7.l.l T4_9.l.r T5_0.l.r ([4524002171218177442] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_7_9_0_b0_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.r T3_7.l.r T4_9.l.l T5_0.l.l suffix823 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.r T3_7.l.r T4_9.l.l T5_0.l.l ([3297518941733547326] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_7_9_0_b0_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.r T3_7.l.r T4_9.l.l T5_0.l.r suffix824 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.r T3_7.l.r T4_9.l.l T5_0.l.r ([4094779221339966210] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_7_9_0_b0_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.r T3_7.l.r T4_9.l.r T5_0.l.l suffix825 = some suffix832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_10.l.r T2_7.l.r T3_7.l.r T4_9.l.r T5_0.l.l ([0, 13, 2317058385954131966, 2929591563847561030, 2831916052245168126, 1623293505106825214, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix832
  | decide +kernel

theorem ok_root_7_9_0_b0_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.r T3_7.l.r T4_9.l.r T5_0.l.r suffix832 = some suffix833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_10.l.r.v).add T2_7.l.r.v).add T3_7.l.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_10.l.r T2_7.l.r T3_7.l.r T4_9.l.r T5_0.l.r ([4096173401302637958] ++ tail) = some tail from by
      intro tail
      rfl) suffix833
  | decide +kernel

theorem ok_root_7_9_0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_7.l T3_7.l T4_9.l T5_0.l suffix533 = some suffix833 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_10.l T2_7.l T3_7.l T4_9.l T5_0.l suffix534 = some suffix833
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix592)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix587)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix584)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix559)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix558)
            · exact ok_root_7_9_0_b0_b0
            · exact ok_root_7_9_0_b0_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix583)
            · exact ok_root_7_9_0_b0_b2
            · exact ok_root_7_9_0_b0_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix585)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix585)
            · exact ok_root_7_9_0_b0_b4
            · exact ok_root_7_9_0_b0_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix586)
            · exact ok_root_7_9_0_b0_b6
            · exact ok_root_7_9_0_b0_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix591)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix589)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix588)
            · exact ok_root_7_9_0_b0_b8
            · exact ok_root_7_9_0_b0_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix590)
            · exact ok_root_7_9_0_b0_b10
            · exact ok_root_7_9_0_b0_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix591)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix591)
            · exact ok_root_7_9_0_b0_b12
            · exact ok_root_7_9_0_b0_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix592)
            · exact ok_root_7_9_0_b0_b14
            · exact ok_root_7_9_0_b0_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix796)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix717)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix657)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix625)
            · exact ok_root_7_9_0_b0_b16
            · exact ok_root_7_9_0_b0_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix690)
            · exact ok_root_7_9_0_b0_b18
            · exact ok_root_7_9_0_b0_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix758)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix743)
            · exact ok_root_7_9_0_b0_b20
            · exact ok_root_7_9_0_b0_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix783)
            · exact ok_root_7_9_0_b0_b22
            · exact ok_root_7_9_0_b0_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix823)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix798)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix797)
            · exact ok_root_7_9_0_b0_b24
            · exact ok_root_7_9_0_b0_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix822)
            · exact ok_root_7_9_0_b0_b26
            · exact ok_root_7_9_0_b0_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix825)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix824)
            · exact ok_root_7_9_0_b0_b28
            · exact ok_root_7_9_0_b0_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix832)
            · exact ok_root_7_9_0_b0_b30
            · exact ok_root_7_9_0_b0_b31

theorem ok_root_7_9_0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_7.l T3_7.l T4_9.l T5_0.r suffix833 = some suffix849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_7.l T3_7.l T4_9.l T5_0.r ([0, 4608986140896114538, 13, 13, 4608801903756969482, 4609804782394480570, 4608217200317855666, 5, 4608695568739166138, 21, 4609627997019941162, 21, 4608181057808247090, 4608260849660094402, 4609452109854063402, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix849
  | decide +kernel

theorem ok_root_7_9_0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_7.l T3_7.l T4_9.r T5_0.l suffix849 = some suffix862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_7.l T3_7.l T4_9.r T5_0.l ([0, 3291398074986929574, 5, 3683262803252789078, 13, 3566214898155265366, 3899032559060785882, 2588446094878842278, 5, 4025642373752790926, 4610846228736195910, 2966892541985112062, 3736862689952013878] ++ tail) = some tail from by
      intro tail
      rfl) suffix862
  | decide +kernel

theorem ok_root_7_9_0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_7.l T3_7.l T4_9.r T5_0.r suffix862 = some suffix863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_7.l T3_7.l T4_9.r T5_0.r ([4006296619128462010] ++ tail) = some tail from by
      intro tail
      rfl) suffix863
  | decide +kernel

theorem ok_root_7_9_0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_7.l T3_7.r T4_9.l T5_0.l suffix863 = some suffix867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_7.l T3_7.r T4_9.l T5_0.l ([0, 806247854893289174, 961565037934198782, 3001579442939265022] ++ tail) = some tail from by
      intro tail
      rfl) suffix867
  | decide +kernel

theorem ok_root_7_9_0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_7.l T3_7.r T4_9.l T5_0.r suffix867 = some suffix868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_7.l T3_7.r T4_9.l T5_0.r ([4509441593459088146] ++ tail) = some tail from by
      intro tail
      rfl) suffix868
  | decide +kernel

theorem ok_root_7_9_0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_7.l T3_7.r T4_9.r T5_0.l suffix868 = some suffix869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_7.l T3_7.r T4_9.r T5_0.l ([2893837795057474862] ++ tail) = some tail from by
      intro tail
      rfl) suffix869
  | decide +kernel

theorem ok_root_7_9_0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_7.l T3_7.r T4_9.r T5_0.r suffix869 = some suffix869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_7.r.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_7.l T3_7.r T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix869
  | decide +kernel

theorem ok_root_7_9_0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_7.r T3_7.l T4_9.l T5_0.l suffix869 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_7.r T3_7.l T4_9.l T5_0.l ([0, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_7_9_0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_7.r T3_7.l T4_9.l T5_0.r suffix875 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_7.r T3_7.l T4_9.l T5_0.r ([0, 13, 13, 13, 21, 21, 21, 13, 13, 13, 4609214409159592474, 21, 21, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_7_9_0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_7.r T3_7.l T4_9.r T5_0.l suffix890 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.l.v) T1_10.l T2_7.r T3_7.l T4_9.r T5_0.l ([3700718650044763654] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_7_9_0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_7.r T3_7.l T4_9.r T5_0.r suffix891 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_7.l.v).add T4_9.r.v).add T5_0.r.v) T1_10.l T2_7.r T3_7.l T4_9.r T5_0.r ([4213794756994448234] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_7_9_0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_7.r T3_7.r T4_9.l T5_0.l suffix892 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.l.v) T1_10.l T2_7.r T3_7.r T4_9.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_7_9_0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_7.r T3_7.r T4_9.l T5_0.r suffix892 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_7.r.v).add T4_9.l.v).add T5_0.r.v) T1_10.l T2_7.r T3_7.r T4_9.l T5_0.r ([3969694380206869122] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel


end MUB6Joint.Seed0Native.Slab10_07
