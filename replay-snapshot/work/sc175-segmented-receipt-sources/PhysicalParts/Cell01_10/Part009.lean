import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_10.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_2_9 : run_root_3_2 T5_9 suffix11077 = some suffix11077 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11077
  | decide +kernel

theorem ok_root_3_2_10 : run_root_3_2 T5_10 suffix11077 = some suffix11077 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11077
  | decide +kernel

theorem ok_root_3_2_11 : run_root_3_2 T5_11 suffix11077 = some suffix11077 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_2 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11077
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix9648 = some suffix11077 := by
  have h12 : allH [] run_root_3_2 suffix11077 = some suffix11077 := rfl
  have h11 := prepend (f := run_root_3_2) ok_root_3_2_11 h12
  have h10 := prepend (f := run_root_3_2) ok_root_3_2_10 h11
  have h9 := prepend (f := run_root_3_2) ok_root_3_2_9 h10
  have h8 := prepend (f := run_root_3_2) ok_root_3_2_8 h9
  have h7 := prepend (f := run_root_3_2) ok_root_3_2_7 h8
  have h6 := prepend (f := run_root_3_2) ok_root_3_2_6 h7
  have h5 := prepend (f := run_root_3_2) ok_root_3_2_5 h6
  have h4 := prepend (f := run_root_3_2) ok_root_3_2_4 h5
  have h3 := prepend (f := run_root_3_2) ok_root_3_2_3 h4
  have h2 := prepend (f := run_root_3_2) ok_root_3_2_2 h3
  have h1 := prepend (f := run_root_3_2) ok_root_3_2_1 h2
  have h0 := prepend (f := run_root_3_2) ok_root_3_2_0 h1
  exact h0

theorem ok_root_3_3 : run_root_3 T4_3 suffix11077 = some suffix11141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([3780921428539710458, 0, 0, 0, 17, 0, 4084770542559041026, 4391015901151490694, 3316621379980414982, 17, 3626142724240962302, 17, 3341678433807230114, 2703860182901530630, 17, 2774225060904874774, 0, 3868599176894736122, 17, 17, 0, 4319363605804371974, 3145669818681556998, 3851631737221246982, 1, 3859591942836295258, 3743544839006818310, 4093779664344552474, 3451317050876006406, 3625405798624747902, 2758158653795647494, 3607866603744116742, 2794319503719604230, 17, 3026919714891198470, 3413736700930516378, 3027627722927009798, 2431951403014567778, 2693161147174327370, 17, 0, 17, 2999405355754292898, 2747442061793435830, 3080470604775424222, 2422945075579184530, 0, 0, 0, 1, 2371605257817366534, 1, 2263184881228832774, 2443390541902839814, 0, 2352685955660853254, 1235661359768727558, 0, 1, 2010966358550282246, 2460684146367406086, 1352342125600403662, 8003150325207062, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11141
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix11141 = some suffix11161 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([0, 3850582311071878422, 3432424621232434358, 3440755650959035614, 3879121011123961030, 4147881236017159622, 3314654350476348806, 3459622140865252566, 4021719380362223246, 0, 0, 2675911168479031302, 0, 0, 3422740380823456982, 3324663685508565858, 3472279813607869846, 13, 3324861597576227698, 2992026233449032530] ++ tail) = some tail from by
      intro tail
      rfl) suffix11161
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix11161 = some suffix11188 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 3224583134907501194, 3206568156762033122, 17, 2954367535079582570, 3323662266697296618, 3386713253975739218, 2936353334113872162, 2837273652869598246, 17, 17, 3215575235900116070, 3260612043578281006, 2801245019009444458, 2891317380697246402, 0, 0, 17, 3305647125419166290, 17, 3125942352269929386, 2900323884486200194, 3323661309347957442, 2873302587395401802, 2738193769896742094, 2946009473374039002, 2648122026483116578] ++ tail) = some tail from by
      intro tail
      rfl) suffix11188
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix11188 = some suffix11191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11191
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix11191 = some suffix11191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11191
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix11191 = some suffix11193 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([7348205896839990, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11193
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix11193 = some suffix11195 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([0, 7286705198937926] ++ tail) = some tail from by
      intro tail
      rfl) suffix11195
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix11195 = some suffix11195 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11195
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix11195 = some suffix11195 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11195
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix9643 = some suffix11195 := by
  have h12 : allH [] run_root_3 suffix11195 = some suffix11195 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

theorem ok_root_4 : run_root T3_4 suffix11195 = some suffix11338 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 0, 0, 2955737940738745682, 2362177584024199398, 3216203449765291014, 2730918359585103878, 2866219647779667974, 2127761703728768338, 3071894746615801674, 2541415570863043526, 2865885850383467086, 3215710869209875754, 2667410808985878662, 2955913589059444742, 2360853772033033354, 2838459632797221590, 0, 1903443002574651398, 2281358128692453382, 1, 1, 1272983772730741118, 1893952575862173702, 1489287629767757830, 2443400251733557254, 2137075978342998022, 1, 1488347315297120398, 980337106468524038, 2317088467880566790, 998715799943532550, 8723192524166218, 378298303666804898, 1787282545900227162, 0, 0, 3377734902469935902, 2883723847417856006, 2865054620033544854, 3206571419515438282, 2919264762232012806, 2973184683718270982, 2973707965143818246, 2756563609209078654, 17, 2973184991949398574, 0, 2479278923480367110, 2325893176733224966, 1966343537518567430, 2443039166425456646, 1, 1, 1, 2145406427771920390, 1732015808570040326, 2460403151999442950, 2523963625369722886, 1, 0, 486386168040525998, 1337151281658030042, 13, 13, 0, 3870069831237028586, 3298473318052391698, 4221095515322695038, 0, 0, 3190518868433045962, 0, 3499961023273020122, 3278626038437677106, 4372999902366533730, 4400022964092639714, 3472281509701567730, 0, 2819257961986788446, 2855287110999657854, 2829267726456065158, 3589373781607739014, 2693157009421372574, 3089475068868897862, 4005397721775860410, 2884221317122463618, 4490700164643940522, 13, 2990957508532538966, 2270645450969934998, 2783229448367992286, 3082441273058306826, 2443053271450917194, 3081939896041613922, 0, 3850583766477594046, 3377706209238895654, 3526323747425439454, 3116496803962735918, 3368698992770628798, 4392197116291902862, 4607275137439771902, 0, 2612093431050439658, 2386913273882356322, 2774223610240314034, 3841576155109811466, 1999602838647422062, 2504007031495863310, 17, 2244472675738687426, 3080888763576359090, 2666136506488968746, 0, 3053447276536482562, 2837274030700702698, 17, 17, 0, 1439, 1439, 1439, 3161533512920942562, 0, 3753337739194036230, 0, 0, 0, 3450971183379007338, 3544347071542252022, 2947086994182236546, 3089966332145710658, 0, 2900324640317519186, 2954368101802166034, 3054946872552968198, 3598382548619964486, 2792238678316926442, 2882310825130972634, 8117541209592422, 2323864839395989978] ++ tail) = some tail from by
      intro tail
      rfl) suffix11338
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix11338 = some suffix11357 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3262211216724598790, 0, 2417063757557260294, 2003633847248465926, 17, 2946493248050782334, 2605362155161632774, 2219357951912386566, 1814947245543682814, 0, 3163525844525232134, 3197562498861437142, 3314656285978260062, 2639116315867166938, 5, 2585073368960440658, 2495001461511060750, 2026785931594874350, 2604108181322673590] ++ tail) = some tail from by
      intro tail
      rfl) suffix11357
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix11357 = some suffix11373 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3163271296438266834, 2283174327987738386, 2849532458622418950, 3030507742547492870, 17, 2957746057945358342, 3165369071246401542, 3325074561480782638, 3361464143549821994, 2900324853585876962, 5, 2404929529642470354, 2405906354123730494, 2828312255968792574, 9, 3171873995672997134] ++ tail) = some tail from by
      intro tail
      rfl) suffix11373
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix11373 = some suffix11405 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 1687401668376795906, 7832017215806542, 0, 2444199644893288666, 2111139997791820130, 1634180417860934202, 3309599292779401526, 0, 2571149283608761302, 1905020488862946986, 0, 0, 2643609779915137726, 3318700552181080070, 0, 17, 3529662168719360006, 4070502004011852302, 2630110587641958182, 0, 0, 2190082022982094446, 0, 3208342786321361842, 3635274518502452510, 0, 1858328029944618022, 1087324638419344790, 0, 6635962526027078] ++ tail) = some tail from by
      intro tail
      rfl) suffix11405
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix11405 = some suffix11431 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 5, 7436519598283790, 0, 5, 0, 2660416149824477378, 0, 2832646525476148802, 3467309925839454958, 0, 2211263679142787290, 2832126456146536178, 3201782385569962674, 0, 0, 13, 0, 1972584572060528062, 0, 2711174763939843050, 0, 1189442787070713670, 0, 5373835844382470] ++ tail) = some tail from by
      intro tail
      rfl) suffix11431
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix11431 = some suffix11438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 3137029826269768458, 13, 3101001029275872122, 3136774739765103386, 13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11438
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix11438 = some suffix11445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([3406990717431704854, 3708529582611029102, 0, 3173199361245502926, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11445
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix11445 = some suffix11447 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([5, 2488346197077531918] ++ tail) = some tail from by
      intro tail
      rfl) suffix11447
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_10.v) T1_1 T2_10 L3 L4 L5 suffix0 = some suffix11447 := by
  have h12 : allH [] run_root suffix11447 = some suffix11447 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_10
