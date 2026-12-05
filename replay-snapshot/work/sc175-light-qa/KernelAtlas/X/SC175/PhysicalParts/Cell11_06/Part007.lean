import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_06.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_1_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_6.r T3_7.r T4_1.r T5_9.l suffix9101 = some suffix9106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.r T2_6.r T3_7.r T4_1.r T5_9.l ([0, 4105667190681530374, 3715476680320539178, 4475093347987363090, 3743561943244348250] ++ tail) = some tail from by
      intro tail
      rfl) suffix9106
  | decide +kernel

theorem ok_root_7_1_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_6.r T3_7.r T4_1.r T5_9.r suffix9106 = some suffix9122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.r T2_6.r T3_7.r T4_1.r T5_9.r ([0, 4609419180466122950, 4608723902553916214, 3526325229306198682, 3431749456525101770, 4609734877540292162, 4609286036211275634, 4004172372767677582, 4147821170412191054, 3771844040848642054, 2801508305621526882, 2972381131185523226, 3619469140644930818, 3601006141248923234, 3414454203808287830, 3463738712810704030] ++ tail) = some tail from by
      intro tail
      rfl) suffix9122
  | decide +kernel

theorem ok_root_7_1_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_7.v).add T4_1.v).add T5_9.v) T1_11 T2_6 T3_7 T4_1 T5_9 suffix7048 = some suffix9122 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_6 T3_7 T4_1 T5_9 suffix7049 = some suffix9122
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8446)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7772)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7228)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7162)
            · exact ok_root_7_1_9_b0
            · exact ok_root_7_1_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7228)
            · exact ok_root_7_1_9_b2
            · exact ok_root_7_1_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7473)
            · exact ok_root_7_1_9_b4
            · exact ok_root_7_1_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7771)
            · exact ok_root_7_1_9_b6
            · exact ok_root_7_1_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7893)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7857)
            · exact ok_root_7_1_9_b8
            · exact ok_root_7_1_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7892)
            · exact ok_root_7_1_9_b10
            · exact ok_root_7_1_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8196)
            · exact ok_root_7_1_9_b12
            · exact ok_root_7_1_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
            · exact ok_root_7_1_9_b14
            · exact ok_root_7_1_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8671)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8466)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8465)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8458)
            · exact ok_root_7_1_9_b16
            · exact ok_root_7_1_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8465)
            · exact ok_root_7_1_9_b18
            · exact ok_root_7_1_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8511)
            · exact ok_root_7_1_9_b20
            · exact ok_root_7_1_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8670)
            · exact ok_root_7_1_9_b22
            · exact ok_root_7_1_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8678)
            · exact ok_root_7_1_9_b24
            · exact ok_root_7_1_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8688)
            · exact ok_root_7_1_9_b26
            · exact ok_root_7_1_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9101)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8834)
            · exact ok_root_7_1_9_b28
            · exact ok_root_7_1_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9106)
            · exact ok_root_7_1_9_b30
            · exact ok_root_7_1_9_b31

theorem ok_root_7_1_10 : run_root_7_1 T5_10 suffix9122 = some suffix9177 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_10 ([0, 0, 0, 17, 3161533512920942562, 17, 0, 75, 4607645517326816594, 4608027915314726510, 2837274030700702698, 3053447276536482562, 0, 3368698992770628798, 4607275137439771902, 3116496803962735918, 3377706209238895654, 4392197116291902862, 3526323747425439454, 3850583766477594046, 4400022964092639714, 3753337739194036230, 0, 2666136506488968746, 17, 3080888763576359090, 3841576155109811466, 2504007031495863310, 2612093431050439658, 2774223610240314034, 2244472675738687426, 1999602838647422062, 2386913273882356322, 3278626038437677106, 3472281509701567730, 0, 0, 3081939896041613922, 4490700164643940522, 2783229448367992286, 2855287110999657854, 3089475068868897862, 3082441273058306826, 4005397721775860410, 2990957508532538966, 3589373781607739014, 2443053271450917194, 2884221317122463618, 2270645450969934998, 2693157009421372574, 2819257961986788446, 13, 2829267726456065158, 3499961023273020122, 4372999902366533730] ++ tail) = some tail from by
      intro tail
      rfl) suffix9177
  | decide +kernel

theorem ok_root_7_1_11 : run_root_7_1 T5_11 suffix9177 = some suffix9177 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9177
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix7019 = some suffix9177 := by
  have h12 : allH [] run_root_7_1 suffix9177 = some suffix9177 := rfl
  have h11 := prepend (f := run_root_7_1) ok_root_7_1_11 h12
  have h10 := prepend (f := run_root_7_1) ok_root_7_1_10 h11
  have h9 := prepend (f := run_root_7_1) ok_root_7_1_9 h10
  have h8 := prepend (f := run_root_7_1) ok_root_7_1_8 h9
  have h7 := prepend (f := run_root_7_1) ok_root_7_1_7 h8
  have h6 := prepend (f := run_root_7_1) ok_root_7_1_6 h7
  have h5 := prepend (f := run_root_7_1) ok_root_7_1_5 h6
  have h4 := prepend (f := run_root_7_1) ok_root_7_1_4 h5
  have h3 := prepend (f := run_root_7_1) ok_root_7_1_3 h4
  have h2 := prepend (f := run_root_7_1) ok_root_7_1_2 h3
  have h1 := prepend (f := run_root_7_1) ok_root_7_1_1 h2
  have h0 := prepend (f := run_root_7_1) ok_root_7_1_0 h1
  exact h0

theorem ok_root_7_2 : run_root_7 T4_2 suffix9177 = some suffix9181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([0, 0, 4608468799779348646, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9181
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix9181 = some suffix9183 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([3852260435304660998, 3654014039620526086] ++ tail) = some tail from by
      intro tail
      rfl) suffix9183
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix9183 = some suffix9185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([3562354343076799922, 3850584418832344394] ++ tail) = some tail from by
      intro tail
      rfl) suffix9185
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix9185 = some suffix9186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([4607447197379941870] ++ tail) = some tail from by
      intro tail
      rfl) suffix9186
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix9186 = some suffix9186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9186
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix9186 = some suffix9186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9186
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix9186 = some suffix9186 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9186
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix9186 = some suffix9189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([4179010899708674054, 3165260886506235410, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix9189
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix9189 = some suffix9192 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([3219673518176077138, 2390712119619323954, 657063757945899762] ++ tail) = some tail from by
      intro tail
      rfl) suffix9192
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix9192 = some suffix9204 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([2166227141603608394, 8678920553392466, 0, 8318847038580546, 8582231269554098, 7496223681169898, 171133064488561058, 702451597077047954, 0, 423307979241027818, 7266550389398534, 1235974221796310438] ++ tail) = some tail from by
      intro tail
      rfl) suffix9204
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix121 = some suffix9204 := by
  have h12 : allH [] run_root_7 suffix9204 = some suffix9204 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_6.v).add T3_8.v).add v.v) T1_11 T2_6 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix9204 = some suffix9349 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([0, 6062847924898918, 581252909305728534, 6114422671724542, 1892458965384863582, 0, 301747200753856454, 0, 1702366650111667726, 17, 1837474321222536886, 2089675891647917638, 1103387470477053702, 1233991391687069678, 1639315383743983446, 0, 1594280765877341654, 1882511047430753662, 2116698631688285446, 2269820907274341574, 1837474896739298934, 2062654800689434126, 2341878432751799718, 2449964720645737814, 2089676510047317446, 2377907117976063310, 1279028371206073910, 1792439097849908518, 1103387676752490374, 1468179194887278334, 1765417302709857862, 1981590016003575270, 0, 2107690959987559726, 17, 2395921610882731150, 17, 17, 2242798725562502590, 2377906671358512494, 2540036644415073550, 2612094178264853710, 2233791663704763766, 17, 17, 17, 1639316289721839046, 1918539440731540838, 2026626209661447390, 17, 1783431134317637254, 2026625505488268830, 2170741148721302926, 2323863493018398014, 1891517834477800990, 17, 2170741294666272118, 17, 2305849480787692638, 1405849225083637758, 0, 1990596317870387054, 2215776290523188990, 1495454878773047294, 0, 2089676192521400086, 2251805701696794286, 2603087005089603142, 2657130106045083118, 2242798725662985742, 2522022177286622614, 2368899034578403278, 2485992547471757158, 2918338747227889406, 2918338644048305814, 1423248421210107902, 1675344344113852382, 2053647343979671326, 2197762471825444526, 2188755538690960942, 1963803049300029438, 2386930905031647230, 2476985240876421022, 0, 2404928028797283926, 2522021584665390598, 2720180432033459614, 2765216368119049558, 2350885082309873086, 2449964248291954038, 2576065329823558990, 17, 2603086073249984270, 2702165213420392118, 2945360164419460678, 2963374502724087286, 1945560287270539110, 2170740259931729654, 2350884816105803350, 2476985571228642814, 2017618375045033598, 2296841895346236886, 2395921061328309646, 2161855750930714622, 2350892474385125374, 2585071580284800822, 2675143538380336862, 2449964050857512518, 2531028809748581886, 2585072279928638686, 752309250409647486, 0, 1513215508795911510, 17, 1130434954218950566, 1531228949813047078, 1657330310442020422, 1927546279376858590, 17, 1351084835978514142, 0, 1094792850277044222, 1558259412531941342, 1909838838245453822, 0, 1396393167555014654, 1693481106284081150, 1837473776021827430, 2071660965109214958, 1927546348137975454, 2098683116731092542, 2089868362453503998, 2278905077317971966, 1261408186614263702, 1576545751141003118, 13, 0, 2467978328672595166, 2720180320029715370, 17, 3107489136665980190, 2747201832062102598, 2558050141099887602, 2963654436051897734, 2972381829944298306] ++ tail) = some tail from by
      intro tail
      rfl) suffix9349
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix9349 = some suffix9481 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 2973802949395880858, 0, 0, 2558051532408081470, 2738195534816468246, 2756209812999986390, 2161734567765601374, 2359892762466569494, 2648123473474456686, 0, 17, 2783231316224773270, 17, 2305849669875067942, 17, 2467979084728601814, 2549043817833106582, 2693159375200332854, 17, 17, 17, 3062454510184704498, 17, 0, 3035432981474139590, 2999404064120905070, 3305648684288663078, 2549043783799791166, 2603086901935148518, 2936353695107587406, 2936353051281620798, 2909331376099245774, 3314655857798708822, 0, 2990396770310012198, 2972382303030914270, 3233591510847462606, 3170541012943387790, 2765216745983708414, 17, 3251605394195758542, 3206569311955852670, 5, 2666137236505070990, 2720180380426947910, 2936353609132981502, 2936353540354976950, 2522022151441468774, 17, 17, 2927345714387148398, 2954367251938135574, 3251605377015856622, 3215576511202188686, 2693158765583322574, 2720180328945978758, 2900324614562442550, 3644184122424826610, 3670440150976568258, 2864295680037858406, 0, 1837474802208443782, 0, 1891518238053960782, 17, 2044640342017191214, 2224784292660038878, 2341878295196003398, 2449964634637872134, 17, 9, 1774423797649526110, 2089676252375116830, 2900324640308160794, 0, 2080668778501869214, 2485993251552865694, 2404927415011028958, 2864295199537659638, 0, 2251805538463182390, 2395920700668653014, 2567057993205427526, 2648122743464668406, 2215777076275465702, 2323863450102214030, 2504007718513724678, 2513013788762378094, 2630107361785220870, 2882309572151758462, 2918338334710517278, 2386913578773368446, 2476985545500724782, 2630108319252205054, 2675144289714277798, 1648339960654516022, 1927545562411093694, 9, 2260812557329657190, 9, 1972968071423471502, 2180098469809803062, 2395919820686823302, 2531027843716804358, 2386913424137989702, 3634621850967391026, 0, 2828267200929991806, 2855288729891040310, 3206569286311697870, 3179547636907490662, 2522021850903292982, 2792237279133060678, 2846280491690585550, 2693158499220450502, 0, 2891317380697246402, 3260612043578281006, 3386713253975739218, 17, 2801245019009444458, 17, 2936353334113872162, 17, 3215575235900116070, 3206568156762033122, 3323662266697296618, 3224583134907501194, 2837273652869598246, 2954367535079582570, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9481
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix9481 = some suffix9485 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 3688454437935048954, 0, 3377705943111141722] ++ tail) = some tail from by
      intro tail
      rfl) suffix9485
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix9485 = some suffix9485 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9485
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix9485 = some suffix9485 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9485
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix9485 = some suffix9487 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 3350684688852150282] ++ tail) = some tail from by
      intro tail
      rfl) suffix9487
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix9487 = some suffix9570 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 3564484763452418002, 0, 0, 4391049287822297114, 4454812879104140666, 3823562100783760898, 4284568123091699530, 0, 1151, 1151, 1151, 1151, 103, 103, 103, 103, 4608326520607323770, 4391674729548973562, 1151, 1151, 4121538118607832130, 3724869988714988534, 1151, 1151, 4499760141202295250, 3787875582694679922, 0, 17, 17, 0, 1151, 1151, 103, 17, 103, 1151, 17, 1151, 1151, 17, 1151, 1151, 17, 3661432058621356554, 0, 3582173706163726754, 13, 0, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 13, 3662693142591006490, 0, 0, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1594280885294697354, 2479354746589801622, 3725343314755128398, 3053445675471464346, 0, 1594280945272925454] ++ tail) = some tail from by
      intro tail
      rfl) suffix9570
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix9570 = some suffix9573 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([0, 2073907635126398030, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9573
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix9573 = some suffix9575 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([3435476861989771250, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9575
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix9575 = some suffix9577 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 3978723569544954926] ++ tail) = some tail from by
      intro tail
      rfl) suffix9577
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix9577 = some suffix9577 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9577
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix9577 = some suffix9579 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9579
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix9204 = some suffix9579 := by
  have h12 : allH [] run_root_8 suffix9579 = some suffix9579 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_6.v).add T3_9.v).add v.v) T1_11 T2_6 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix9579 = some suffix9581 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([851187565684911598, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9581
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix9581 = some suffix9583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 2094180942650326478] ++ tail) = some tail from by
      intro tail
      rfl) suffix9583
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix9583 = some suffix9583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9583
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix9583 = some suffix9583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9583
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix9583 = some suffix9583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9583
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix9583 = some suffix9588 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 3859591696682698162, 2666138198242904234, 2476987594535241482, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9588
  | decide +kernel

noncomputable def run_root_9_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_9.v).add T4_6.v).add v.v) T1_11 T2_6 T3_9 T4_6 v

theorem ok_root_9_6_0 : run_root_9_6 T5_0 suffix9588 = some suffix9588 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9588
  | decide +kernel

theorem ok_root_9_6_1 : run_root_9_6 T5_1 suffix9588 = some suffix9588 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9588
  | decide +kernel

theorem ok_root_9_6_2 : run_root_9_6 T5_2 suffix9588 = some suffix9588 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9588
  | decide +kernel

theorem ok_root_9_6_3 : run_root_9_6 T5_3 suffix9588 = some suffix9588 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9588
  | decide +kernel

theorem ok_root_9_6_4 : run_root_9_6 T5_4 suffix9588 = some suffix9588 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9588
  | decide +kernel

theorem ok_root_9_6_5 : run_root_9_6 T5_5 suffix9588 = some suffix9588 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9588
  | decide +kernel

theorem ok_root_9_6_6 : run_root_9_6 T5_6 suffix9588 = some suffix9592 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_6 ([0, 3673028551681418970, 2975216899360557210, 2948388815877449754] ++ tail) = some tail from by
      intro tail
      rfl) suffix9592
  | decide +kernel

theorem ok_root_9_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_6.l T3_9.l T4_6.l T5_7.l suffix9593 = some suffix9674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_6.l T3_9.l T4_6.l T5_7.l ([0, 4428143253909513482, 3823852449263289698, 4401881615896307410, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 4401469230668387466, 3752217170769372370, 4519247885267408450, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 4274282308297488306, 4590104864323557762, 4274687031655364426, 4527454889340983570, 4302371536148087970, 3698120369754965226, 4257625939792905250, 3599401920845743202, 4112829380925097674] ++ tail) = some tail from by
      intro tail
      rfl) suffix9674
  | decide +kernel

theorem ok_root_9_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_6.l T3_9.l T4_6.l T5_7.r suffix9674 = some suffix9802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_6.l T3_9.l T4_6.l T5_7.r ([0, 2954368231359383138, 17, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 2927346779967767930, 2152728158911293098, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 3481288923980204050, 3778525632071502322, 2756209581164964290, 3652425761703397282, 2828267613457123354, 2815151110322625510, 2630108920707402170, 2918338876263589306, 17, 2963375465276097578, 2792449261816898794, 1963576639705736762, 3508309894922921898, 3499549029339678498, 2702166454649808842] ++ tail) = some tail from by
      intro tail
      rfl) suffix9802
  | decide +kernel

theorem ok_root_9_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_6.l T3_9.l T4_6.r T5_7.l suffix9802 = some suffix9936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_6.l T3_9.l T4_6.r T5_7.l ([0, 3718046955186161810, 0, 103, 103, 1151, 103, 103, 103, 103, 103, 103, 103, 1151, 103, 103, 103, 103, 103, 103, 1151, 1151, 103, 103, 103, 103, 1151, 103, 1151, 103, 103, 103, 0, 1151, 1151, 103, 1151, 1151, 1151, 1151, 3754242878089742418, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 13, 0, 103, 103, 1347, 103, 103, 1347, 1347, 103, 103, 103, 1347, 1347, 103, 1347, 103, 103, 1347, 103, 103, 3789611968182364786, 13, 13, 3843857473963227738, 13, 13, 3635838670761821842, 13, 3771861452828911202, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 1347, 103, 103, 103, 13, 103, 103, 103, 103, 2353201181706631490, 13, 3852389684656678978, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix9936
  | decide +kernel

theorem ok_root_9_6_7_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.l suffix9937 = some suffix9970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.l ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 1151, 103, 103, 103, 103, 103, 103, 103, 1151, 103, 103, 103, 103, 103, 103, 1151, 1151, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix9970
  | decide +kernel

theorem ok_root_9_6_7_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.r suffix9970 = some suffix9995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.r ([0, 103, 4705787926255298, 1151, 103, 103, 103, 6248899873667362, 1151, 1151, 103, 103, 103, 5756078280367010, 1151, 1151, 103, 103, 103, 5171671551653530, 17, 103, 103, 103, 752108927851009882] ++ tail) = some tail from by
      intro tail
      rfl) suffix9995
  | decide +kernel

theorem ok_root_9_6_7_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.l suffix9995 = some suffix10019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.l ([0, 1151, 1151, 1151, 103, 103, 1151, 1151, 1151, 1151, 103, 103, 1151, 1151, 1151, 1151, 103, 103, 1151, 1151, 1151, 103, 103, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix10019
  | decide +kernel

theorem ok_root_9_6_7_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.r suffix10019 = some suffix10020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.r ([6176508434915150] ++ tail) = some tail from by
      intro tail
      rfl) suffix10020
  | decide +kernel

theorem ok_root_9_6_7_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.l suffix10020 = some suffix10053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.l ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix10053
  | decide +kernel

theorem ok_root_9_6_7_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.r suffix10053 = some suffix10086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.r ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix10086
  | decide +kernel

theorem ok_root_9_6_7_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.l suffix10086 = some suffix10119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.l ([0, 103, 103, 1151, 1151, 103, 103, 103, 103, 103, 103, 1151, 1151, 103, 103, 103, 103, 103, 103, 1151, 1151, 103, 103, 103, 103, 103, 103, 1151, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix10119
  | decide +kernel

theorem ok_root_9_6_7_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.r suffix10119 = some suffix10148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.r ([0, 103, 7057830602439290, 8055606425300302, 103, 103, 103, 21, 103, 103, 927228704149679990, 103, 103, 103, 8011660353334710, 103, 103, 7242037496855330, 103, 103, 103, 6969796913691098, 103, 103, 1151, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix10148
  | decide +kernel

theorem ok_root_9_6_7_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.l suffix10148 = some suffix10149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.l ([3689481643721329782] ++ tail) = some tail from by
      intro tail
      rfl) suffix10149
  | decide +kernel

theorem ok_root_9_6_7_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.r suffix10149 = some suffix10150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.r ([2567057589344840998] ++ tail) = some tail from by
      intro tail
      rfl) suffix10150
  | decide +kernel

theorem ok_root_9_6_7_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.l suffix10150 = some suffix10151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.l ([3064813902498598022] ++ tail) = some tail from by
      intro tail
      rfl) suffix10151
  | decide +kernel

theorem ok_root_9_6_7_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.r suffix10151 = some suffix10152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.r ([2127194753268346878] ++ tail) = some tail from by
      intro tail
      rfl) suffix10152
  | decide +kernel

theorem ok_root_9_6_7_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.l suffix10152 = some suffix10153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.l ([2495895934258855934] ++ tail) = some tail from by
      intro tail
      rfl) suffix10153
  | decide +kernel

theorem ok_root_9_6_7_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.r suffix10153 = some suffix10182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.r ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix10182
  | decide +kernel

theorem ok_root_9_6_7_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.l suffix10182 = some suffix10183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.l T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.l ([2105094380722155518] ++ tail) = some tail from by
      intro tail
      rfl) suffix10183
  | decide +kernel

theorem ok_root_9_6_7_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.r suffix10183 = some suffix10196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.l T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.r ([0, 103, 1, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix10196
  | decide +kernel

theorem ok_root_9_6_7_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.l suffix10196 = some suffix10197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.l ([2490495163088865782] ++ tail) = some tail from by
      intro tail
      rfl) suffix10197
  | decide +kernel

theorem ok_root_9_6_7_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.r suffix10197 = some suffix10198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.l.l T4_6.r.l T5_7.r.r ([1729388952150837258] ++ tail) = some tail from by
      intro tail
      rfl) suffix10198
  | decide +kernel

theorem ok_root_9_6_7_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.l suffix10198 = some suffix10199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.l ([2451506317503646018] ++ tail) = some tail from by
      intro tail
      rfl) suffix10199
  | decide +kernel

theorem ok_root_9_6_7_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.r suffix10199 = some suffix10200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.l.l T4_6.r.r T5_7.r.r ([526926855379352354] ++ tail) = some tail from by
      intro tail
      rfl) suffix10200
  | decide +kernel

theorem ok_root_9_6_7_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.l suffix10200 = some suffix10233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.l ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix10233
  | decide +kernel

theorem ok_root_9_6_7_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.r suffix10233 = some suffix10234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.l.r T4_6.r.l T5_7.r.r ([1125905700207917658] ++ tail) = some tail from by
      intro tail
      rfl) suffix10234
  | decide +kernel

theorem ok_root_9_6_7_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.l suffix10234 = some suffix10265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.l ([0, 103, 103, 1347, 1347, 103, 103, 103, 103, 103, 103, 1347, 1151, 103, 103, 103, 103, 1347, 103, 1347, 1703061284275655850, 103, 103, 1347, 1347, 103, 103, 103, 103, 1347, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix10265
  | decide +kernel

theorem ok_root_9_6_7_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.r suffix10265 = some suffix10266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.l T3_9.l.r T4_6.r.r T5_7.r.r ([5204584955681378] ++ tail) = some tail from by
      intro tail
      rfl) suffix10266
  | decide +kernel

theorem ok_root_9_6_7_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.l suffix10266 = some suffix10267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.l ([3670834141875611970] ++ tail) = some tail from by
      intro tail
      rfl) suffix10267
  | decide +kernel

theorem ok_root_9_6_7_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.r suffix10267 = some suffix10268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.l.l T4_6.r.l T5_7.r.r ([2675144186820610442] ++ tail) = some tail from by
      intro tail
      rfl) suffix10268
  | decide +kernel

theorem ok_root_9_6_7_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.l suffix10268 = some suffix10269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.l ([3190263781924088386] ++ tail) = some tail from by
      intro tail
      rfl) suffix10269
  | decide +kernel

theorem ok_root_9_6_7_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.r suffix10269 = some suffix10270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.l.l T4_6.r.r T5_7.r.r ([2504023391471357198] ++ tail) = some tail from by
      intro tail
      rfl) suffix10270
  | decide +kernel

theorem ok_root_9_6_7_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.l suffix10270 = some suffix10271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.l ([3509091755181697226] ++ tail) = some tail from by
      intro tail
      rfl) suffix10271
  | decide +kernel

theorem ok_root_9_6_7_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.r suffix10271 = some suffix10272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.l.r T4_6.r.l T5_7.r.r ([2476985855041022306] ++ tail) = some tail from by
      intro tail
      rfl) suffix10272
  | decide +kernel

theorem ok_root_9_6_7_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.l suffix10272 = some suffix10273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_11.l.r T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.l ([3082362108937931306] ++ tail) = some tail from by
      intro tail
      rfl) suffix10273
  | decide +kernel

theorem ok_root_9_6_7_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.r suffix10273 = some suffix10274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_11.l.r T2_6.l.r T3_9.l.r T4_6.r.r T5_7.r.r ([1981931462104526078] ++ tail) = some tail from by
      intro tail
      rfl) suffix10274
  | decide +kernel

theorem ok_root_9_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_6.l T3_9.l T4_6.r T5_7.r suffix9936 = some suffix10274 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.l T3_9.l T4_6.r T5_7.r suffix9937 = some suffix10274
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10196)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10148)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9970)
            · exact ok_root_9_6_7_b3_b0
            · exact ok_root_9_6_7_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10019)
            · exact ok_root_9_6_7_b3_b2
            · exact ok_root_9_6_7_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10053)
            · exact ok_root_9_6_7_b3_b4
            · exact ok_root_9_6_7_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10119)
            · exact ok_root_9_6_7_b3_b6
            · exact ok_root_9_6_7_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10149)
            · exact ok_root_9_6_7_b3_b8
            · exact ok_root_9_6_7_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10151)
            · exact ok_root_9_6_7_b3_b10
            · exact ok_root_9_6_7_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10153)
            · exact ok_root_9_6_7_b3_b12
            · exact ok_root_9_6_7_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10183)
            · exact ok_root_9_6_7_b3_b14
            · exact ok_root_9_6_7_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10266)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10197)
            · exact ok_root_9_6_7_b3_b16
            · exact ok_root_9_6_7_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10199)
            · exact ok_root_9_6_7_b3_b18
            · exact ok_root_9_6_7_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10233)
            · exact ok_root_9_6_7_b3_b20
            · exact ok_root_9_6_7_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10265)
            · exact ok_root_9_6_7_b3_b22
            · exact ok_root_9_6_7_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10267)
            · exact ok_root_9_6_7_b3_b24
            · exact ok_root_9_6_7_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10269)
            · exact ok_root_9_6_7_b3_b26
            · exact ok_root_9_6_7_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10271)
            · exact ok_root_9_6_7_b3_b28
            · exact ok_root_9_6_7_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10273)
            · exact ok_root_9_6_7_b3_b30
            · exact ok_root_9_6_7_b3_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_06
