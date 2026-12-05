import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell10_01
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_1.v).add v.v) T1_10 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7654450015669518, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix2 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 638253312624037326, 0, 1070634060653755502, 1291011375424818454] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix9 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 13, 2164683314855381786, 2011385005907577722, 13, 2119445008685435658, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix16 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 1579227971980369670, 0, 7674492844281670, 2541590487037750250, 0, 0, 1542820658673315262, 13, 0, 0, 7529584214698674, 0, 1849598468229121778, 539095610567862490, 0, 1786939499753771758, 7974766315521602, 6986729519376578, 0, 21, 0, 385712500043160590, 21, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix42 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 1965490694399204678, 0, 276632725070224790, 6002782148086822, 2170742623314279710, 2242800055011281842, 0, 0, 1225278162781236846, 0, 2630110587641958182, 2623742615005721102, 2813053266805452806, 0, 9, 0, 2696117487152267270, 1669156606281294526, 0, 0, 313433428925769386, 7356449661625302, 7092974759305526, 6925200374803002, 6890247528728930, 6934210617141466, 0, 421582641347697742, 6987261867944706, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix74 = some suffix90 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2540037441019710734, 17, 2828312255968792574, 2765217958918712894, 3442230788112870354, 21, 4113882223447918562, 4607910108216599594, 4608741192634344238, 2766382692351860742, 2677102313380315142, 9, 2109015846032113670, 2488030628753670150, 6125331888973586, 2621102114439162834] ++ tail) = some tail from by
      intro tail
      rfl) suffix90
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix90 = some suffix109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3251606181845937590, 4084772631777914350, 3635309367867387150, 3861329290220267858, 21, 3690702428667422938, 4609683069026042462, 4547432921139273942, 3583046704471728134, 0, 3780218729746998014, 3253589376845660166, 2866711670903021574, 2839365630219051134, 9, 3581718908683141126, 3163438639936012294, 0, 3036890498002141190] ++ tail) = some tail from by
      intro tail
      rfl) suffix109
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix109 = some suffix252 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([4023160058750716378, 4563697682257810022, 3592186315667932634, 3443936809252734442, 3836651112513007686, 0, 3880592142664097798, 3011705431025846034, 3475923372031362386, 0, 3909040918445614658, 2876713850351708546, 4098272229244088822, 3048290440348428138, 0, 0, 0, 4213865984357044230, 0, 0, 2687507658707822562, 0, 435, 435, 435, 9, 9, 1958122121928862698, 1678758671400200962, 0, 4169767032233199146, 3899435584798247090, 4151214952660543426, 9, 2606938908367440910, 3548717960981630062, 3345450116779955466, 2318506823371885234, 3183610599399565922, 2633863757698452458, 0, 1597608343919131902, 1362972211408600462, 1097811653957700798, 1642966501309500718, 1246798644912389854, 1210436846193929254, 602547249795661246, 0, 3038566359763700322, 3466293975749617994, 2641950525870492426, 2408973278600670686, 3129364029368142998, 2201596117599751766, 13, 2588624210620209322, 3574529900212127618, 2011534538701249210, 1958332686995745862, 3030759851570850974, 1472162983457185414, 2597763351646260358, 2507920597727030654, 3030540112454167646, 3120323435955238130, 980981602840287714, 2310192939214354530, 3210297984284461106, 2786879351297186522, 0, 2453230350070729162, 0, 0, 989696809905069438, 2155948794073434898, 1642877085791140586, 13, 13, 3416296984902010842, 4042290336998273198, 0, 0, 1, 3127542732367790086, 3290006664490655750, 3290006193184440326, 3415878919090192390, 1, 1, 1, 2875956476153815046, 3307826888803303430, 3483124767104450566, 2956845201758511110, 0, 3073156986341769774, 9, 3244416917056144254, 2713704250351370246, 2948111418700414982, 2848918006655385606, 2542409219473966282, 3527607132292104854, 3028736236126208006, 2938304083480470302, 0, 2560533890646723162, 3555750570487003298, 3879984888413164618, 3771890834372153350, 0, 3235295026785296390, 3519549260432248838, 3528126103108755598, 1, 2857871820837462022, 3298055039031042054, 3519223590284468230, 3707759734688464902, 3734231757530177918, 1, 1, 3019702177210802182, 3046451311208456198, 0, 3027725166246847190, 3135925906298684554, 2551407658467393542, 2596531890288918662, 2163904849998816554, 3225404163167339086, 3472978997168784326, 3197969147928160074, 3377796475221017938, 2812255617012973574, 3001327851089027078, 2694643511242564614, 2820665137552212198, 2351846572736185682, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix252
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_1.v).add T3_8.v).add v.v) T1_10 T2_1 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix252 = some suffix252 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix252
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix252 = some suffix252 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix252
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix252 = some suffix254 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([3977856291090470726, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix254
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix254 = some suffix256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([0, 4014997720921019190] ++ tail) = some tail from by
      intro tail
      rfl) suffix256
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix256 = some suffix256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix256
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix256 = some suffix259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix259
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix259 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 3021463394858617378, 2679171192231357402, 2453983204422847694, 3021173703609673802, 2670375476545858242, 2417664664615275394, 2733249571930729386, 9, 2778286160490654290, 9, 0, 0, 2255201522279787202, 2588705019849534058, 1733038545396649006, 2201772734708231270, 9, 9, 2165419268226116646, 2606579007288297762, 1498772620843092818, 2066445483511786218, 2120216438242872170, 9, 2399781704990231522, 2345545575235897994] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix286 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([0, 2390342682689506130, 2192456977558154098, 13, 1967840039487421846, 2381634549998037858, 2165901829277191382, 0, 3565578800725303302, 0, 0, 0, 819316993709039246, 1841325739873406166, 1769515054101564806, 1125816348320570822, 881944670667922630, 1499106073514069214, 2102525722000075958, 1697536229764332822] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix306 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([0, 4024602690054000662, 0, 3853027390214291662, 3038253205334138886, 0, 2777044487688151046, 1, 3529620845755441158, 0, 3978353479870619654, 0, 3101039232683204614, 3308363042078547974, 1, 2822273083516182534, 1, 0, 0, 3307827633489814930, 3173537664140493022, 3038350845715816630, 2560563874435278498, 0, 9, 9, 3861207532192490570, 3618636708551182178, 0, 3492422073432276998, 3271156429623354778, 3996974841913278470, 9, 2822071176508391430, 3010959331235598342, 2939331780792434694, 3128202239927275902, 3933483685712486406, 4148834409605813274, 4582019211440943110, 4005013349480109658, 1, 3564575638368382982, 3353407147041595398, 4060059179740295174, 0, 9, 9, 3307421634527606522, 0, 4087336611139191574, 9, 3110793832852455430, 3020238405761918114, 9, 4609277641998095102, 9, 3664383712766590982, 4177354401200796294, 3898324154234484226, 0, 9, 0, 404475150075198458] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

noncomputable def run_root_8_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_1.v).add T3_8.v).add T4_9.v).add v.v) T1_10 T2_1 T3_8 T4_9 v

theorem ok_root_8_9_0 : run_root_8_9 T5_0 suffix370 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_8_9_1 : run_root_8_9 T5_1 suffix370 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_8_9_2 : run_root_8_9 T5_2 suffix370 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_8_9_3 : run_root_8_9 T5_3 suffix370 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_3 ([3281287629483546562] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_8_9_4 : run_root_8_9 T5_4 suffix371 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_4 ([3528995195066520842] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_8_9_5 : run_root_8_9 T5_5 suffix372 = some suffix443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_9 T5_5 ([0, 3735705102305071910, 0, 2488841153002127366, 2101417407930659438, 2489087615438303502, 1, 2210158291874603014, 3200682031642055550, 4122961190622072886, 0, 3599796669137494470, 2982812316624123074, 3789106183026570134, 3010036224527193722, 4409823987981172742, 3752166990959100662, 4608157898149118550, 3986424540334167242, 3752848353436636354, 3960848928806540770, 5, 3362265707081465862, 0, 1, 2938830992638066694, 2713818258062790662, 2677517469023514630, 3119159807422103558, 2695716637117608342, 1, 2335805936755974150, 2624159032832278534, 2327018768889204742, 1, 3280831339999297542, 3010756340979433478, 3136496915644350470, 3290216385201389574, 3564645914295197702, 3200057084964786182, 3424806585708097542, 1, 1, 2957187421111828486, 1, 2759011918060945414, 3618927253867491334, 0, 2254047214337078046, 2236182048685430090, 1876712227407401222, 2848012191910220030, 2857186413919605510, 2434568572552634374, 2461766247114240006, 0, 3443850195408973830, 2587752772669543658, 2678474855847010310, 2291390409210916870, 4078284652473090054, 3591685890839155182, 3290181518504236506, 3119519051674345478, 2876360509442985990, 3102072457373167622, 0, 2704353627362825738, 2452961272258367918, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix443
  | decide +kernel

theorem ok_root_8_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_1.l T3_8.l T4_9.l T5_6.l suffix444 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_1.l T3_8.l T4_9.l T5_6.l ([0, 2685662700743608226, 2694863413859879202] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_8_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_1.l T3_8.l T4_9.l T5_6.r suffix447 = some suffix448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_1.l T3_8.l T4_9.l T5_6.r ([2811991629309970682] ++ tail) = some tail from by
      intro tail
      rfl) suffix448
  | decide +kernel

theorem ok_root_8_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_1.l T3_8.l T4_9.r T5_6.l suffix448 = some suffix448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_1.l T3_8.l T4_9.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix448
  | decide +kernel

theorem ok_root_8_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_1.l T3_8.l T4_9.r T5_6.r suffix448 = some suffix448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_1.l T3_8.l T4_9.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix448
  | decide +kernel

theorem ok_root_8_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_1.l T3_8.r T4_9.l T5_6.l suffix448 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_1.l T3_8.r T4_9.l T5_6.l ([3519717036244990298] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_8_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_1.l T3_8.r T4_9.l T5_6.r suffix449 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_1.l T3_8.r T4_9.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_8_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_1.l T3_8.r T4_9.r T5_6.l suffix449 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_1.l T3_8.r T4_9.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_8_9_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_1.l T3_8.r T4_9.r T5_6.r suffix449 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_1.l T3_8.r T4_9.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_8_9_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_1.r T3_8.l T4_9.l T5_6.l suffix449 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_1.r T3_8.l T4_9.l T5_6.l ([0, 2308204757448655838, 2181602589578094554, 1929823224381568450, 13, 2290357484571944306, 2163737724414830930, 1884954353858025274, 1785426560406424074, 1966766643352346630, 1732078256173147218, 1507302896512918046, 13, 1867947108050624710, 1678175797956601298, 1444384443149734830, 1272746279060064082] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_8_9_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_1.r T3_8.l T4_9.l T5_6.r suffix466 = some suffix471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_1.r T3_8.l T4_9.l T5_6.r ([0, 1623499283001428066, 13, 1623604715724196274, 1200240083427093074] ++ tail) = some tail from by
      intro tail
      rfl) suffix471
  | decide +kernel

theorem ok_root_8_9_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_1.r T3_8.l T4_9.r T5_6.l suffix471 = some suffix472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_1.r T3_8.l T4_9.r T5_6.l ([1993128705828607394] ++ tail) = some tail from by
      intro tail
      rfl) suffix472
  | decide +kernel

theorem ok_root_8_9_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_1.r T3_8.l T4_9.r T5_6.r suffix472 = some suffix473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_1.r T3_8.l T4_9.r T5_6.r ([1353283306004539674] ++ tail) = some tail from by
      intro tail
      rfl) suffix473
  | decide +kernel

theorem ok_root_8_9_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_1.r T3_8.r T4_9.l T5_6.l suffix473 = some suffix480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.l T2_1.r T3_8.r T4_9.l T5_6.l ([0, 2254583774065571674, 2136944824758479626, 1769140595047731862, 1579325304329406362, 1354501566618506602, 1182859004398590170] ++ tail) = some tail from by
      intro tail
      rfl) suffix480
  | decide +kernel

theorem ok_root_8_9_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_1.r T3_8.r T4_9.l T5_6.r suffix480 = some suffix481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.l T2_1.r T3_8.r T4_9.l T5_6.r ([2182437461955791178] ++ tail) = some tail from by
      intro tail
      rfl) suffix481
  | decide +kernel

theorem ok_root_8_9_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_1.r T3_8.r T4_9.r T5_6.l suffix481 = some suffix482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.l T2_1.r T3_8.r T4_9.r T5_6.l ([2128535100512540962] ++ tail) = some tail from by
      intro tail
      rfl) suffix482
  | decide +kernel

theorem ok_root_8_9_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_1.r T3_8.r T4_9.r T5_6.r suffix482 = some suffix483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.l T2_1.r T3_8.r T4_9.r T5_6.r ([1227736670087838774] ++ tail) = some tail from by
      intro tail
      rfl) suffix483
  | decide +kernel

theorem ok_root_8_9_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_1.l T3_8.l T4_9.l T5_6.l suffix483 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_1.l T3_8.l T4_9.l T5_6.l ([0, 3423544954010281602, 3233997850046458450, 2874211353220065282, 2801713953688537818, 3581285289841584218, 3189348529678183250, 2901408872751970690, 2828885084857642022, 4309953292540454202, 3742499438173292946, 3607436075340506914, 3287636151281773122, 4607260970042140490, 3859751125962541810, 3814610454099134714, 3431751321925856178] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_8_9_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_1.l T3_8.l T4_9.l T5_6.r suffix500 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_1.l T3_8.l T4_9.l T5_6.r ([3342462352844318898] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_8_9_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_1.l T3_8.l T4_9.r T5_6.l suffix501 = some suffix502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_1.l T3_8.l T4_9.r T5_6.l ([3571776714546534266] ++ tail) = some tail from by
      intro tail
      rfl) suffix502
  | decide +kernel

theorem ok_root_8_9_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_1.l T3_8.l T4_9.r T5_6.r suffix502 = some suffix503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_1.l T3_8.l T4_9.r T5_6.r ([3242600421371374026] ++ tail) = some tail from by
      intro tail
      rfl) suffix503
  | decide +kernel

theorem ok_root_8_9_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_1.l T3_8.r T4_9.l T5_6.l suffix503 = some suffix504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_1.l T3_8.r T4_9.l T5_6.l ([4410497376579156074] ++ tail) = some tail from by
      intro tail
      rfl) suffix504
  | decide +kernel

theorem ok_root_8_9_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_1.l T3_8.r T4_9.l T5_6.r suffix504 = some suffix505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_1.l T3_8.r T4_9.l T5_6.r ([3226172969388722642] ++ tail) = some tail from by
      intro tail
      rfl) suffix505
  | decide +kernel

theorem ok_root_8_9_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_1.l T3_8.r T4_9.r T5_6.l suffix505 = some suffix506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_1.l T3_8.r T4_9.r T5_6.l ([3500681751536081386] ++ tail) = some tail from by
      intro tail
      rfl) suffix506
  | decide +kernel

theorem ok_root_8_9_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_1.l T3_8.r T4_9.r T5_6.r suffix506 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_1.l T3_8.r T4_9.r T5_6.r ([3463813467319962638] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

theorem ok_root_8_9_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_1.r T3_8.l T4_9.l T5_6.l suffix507 = some suffix751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.l.v) T1_10.r T2_1.r T3_8.l T4_9.l T5_6.l ([0, 3100380895012380950, 2892581992252499594, 2505817783788684298, 2379198023778224098, 3226631217908040366, 2964762628186130522, 3362082254339216642, 2857164524204836706, 2542830841451577350, 2434340730780025206, 2110494743683645446, 1893768038648251402, 0, 323, 323, 447, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 3056479498718511770, 2633396316671775218, 0, 447, 447, 447, 447, 1289881067839466518, 447, 13, 447, 447, 447, 447, 323, 447, 447, 447, 447, 447, 447, 447, 323, 447, 447, 447, 447, 447, 447, 447, 323, 323, 447, 447, 3797998276891353094, 4076030260057126018, 3342810015401197982, 3153012317086770874, 0, 4607577638597542774, 3877607134894566106, 4607647792395978146, 3940657434987047950, 447, 323, 447, 447, 323, 323, 447, 323, 4608015583830701074, 4517117066724276578, 4598181688050473570, 447, 447, 447, 323, 4186035606292201478, 447, 4608557925204825386, 4608778507329033058, 4072186445280417306, 2956888765754613766, 3262588890194616326, 2695574979979706374, 2703888206019264814, 0, 323, 323, 447, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 447, 323, 447, 447, 323, 323, 323, 323, 323, 447, 323, 323, 323, 323, 323, 0, 323, 323, 323, 447, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 447, 447, 447, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 0, 447, 447, 447, 447, 447, 323, 447, 447, 447, 447, 447, 447, 323, 323, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 323, 447, 447, 0, 447, 447, 447, 447, 323, 323, 447, 447, 447, 447, 447, 447, 323, 323, 447, 447, 447, 447, 447, 447, 323, 447, 447, 447, 447, 447, 447, 447, 323, 323, 447, 447] ++ tail) = some tail from by
      intro tail
      rfl) suffix751
  | decide +kernel

theorem ok_root_8_9_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_1.r T3_8.l T4_9.l T5_6.r suffix751 = some suffix848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_6.r.v) T1_10.r T2_1.r T3_8.l T4_9.l T5_6.r ([0, 2649250782979435026, 2306731410588945138, 9, 2315817774462553158, 2244582477633750818, 1767148278692202530, 2280742855270590634, 9, 0, 13, 13, 13, 1105303851698089046, 13, 13, 447, 13, 447, 1820342650631147294, 9, 447, 13, 447, 13, 447, 13, 447, 1586348949627686662, 447, 13, 1793923301704625138, 3252205075408333194, 3008422139057023666, 3234445424293931642, 3035672143106337778, 3063727024103527850, 2505065716289078994, 2360730324736797306, 0, 9, 447, 323, 323, 9, 3360791739961342386, 447, 2658010991550057678, 323, 9, 323, 9, 447, 323, 447, 9, 4193754373127403634, 447, 3288285588128758806, 323, 323, 3270332676371037302, 2739528766453656170, 0, 447, 2477506766072909486, 447, 13, 447, 2486584265352302302, 447, 2081128950232256510, 447, 447, 447, 447, 323, 447, 447, 447, 447, 2972682337427156526, 447, 447, 447, 2972761424954904158, 447, 447, 447, 447, 447, 447, 323, 447, 447, 447, 2414905169602644858] ++ tail) = some tail from by
      intro tail
      rfl) suffix848
  | decide +kernel

theorem ok_root_8_9_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_1.r T3_8.l T4_9.r T5_6.l suffix848 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.l.v) T1_10.r T2_1.r T3_8.l T4_9.r T5_6.l ([0, 2100467429406488090, 13, 2073604161341298586, 1974049979702893106, 1660003071789306446, 13, 1606091817722737638, 1443443260760487770, 2694344445961307314, 2585725890429831218, 2721471596866385498, 2883403270411466630, 2262192396072835122, 2189646618176526986, 2281103884654247942, 2100353079904494634, 1839619291613033190, 13, 0, 447, 447, 447, 447, 447, 447, 1043229731048134226, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 403, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 0, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 1803704843899221130, 1659061889466652586] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_8_9_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_1.r T3_8.l T4_9.r T5_6.r suffix933 = some suffix969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_6.r.v) T1_10.r T2_1.r T3_8.l T4_9.r T5_6.r ([0, 13, 13, 1352905074469751362, 2522235690236832522, 2549283676137237614, 1973724523893188634, 0, 447, 13, 447, 13, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 447, 13, 447, 447, 447, 447, 447, 447, 447, 447, 1937242727165217926, 1577513310311713378] ++ tail) = some tail from by
      intro tail
      rfl) suffix969
  | decide +kernel

theorem ok_root_8_9_6_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.l suffix970 = some suffix971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.l ([3407091861944169706] ++ tail) = some tail from by
      intro tail
      rfl) suffix971
  | decide +kernel

theorem ok_root_8_9_6_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.r suffix971 = some suffix972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.r ([2902054808584137242] ++ tail) = some tail from by
      intro tail
      rfl) suffix972
  | decide +kernel

theorem ok_root_8_9_6_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.l suffix972 = some suffix973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.l ([3664491378064234222] ++ tail) = some tail from by
      intro tail
      rfl) suffix973
  | decide +kernel

theorem ok_root_8_9_6_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.r suffix973 = some suffix974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.r ([3353149820763548006] ++ tail) = some tail from by
      intro tail
      rfl) suffix974
  | decide +kernel

theorem ok_root_8_9_6_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.l suffix974 = some suffix975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.l ([3682356718924208306] ++ tail) = some tail from by
      intro tail
      rfl) suffix975
  | decide +kernel

theorem ok_root_8_9_6_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.r suffix975 = some suffix976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.r ([2830331010814331794] ++ tail) = some tail from by
      intro tail
      rfl) suffix976
  | decide +kernel

theorem ok_root_8_9_6_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.l suffix976 = some suffix977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.l ([2434436947586849186] ++ tail) = some tail from by
      intro tail
      rfl) suffix977
  | decide +kernel

theorem ok_root_8_9_6_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.r suffix977 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.r ([2334786549457616238] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_8_9_6_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.l suffix978 = some suffix998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.l ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix998
  | decide +kernel

theorem ok_root_8_9_6_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.r suffix998 = some suffix1029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.r ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1029
  | decide +kernel

theorem ok_root_8_9_6_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.l suffix1029 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.l ([0, 323, 854149009391065098, 323, 575519526339220858, 323, 323, 323, 1106728580647228594, 447, 323, 323, 5, 1043273771135277026, 323, 323, 447, 323, 323, 323, 972161234163995318, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_8_9_6_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.r suffix1051 = some suffix1084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.r ([0, 323, 1271928241955851398, 961769206905780794, 13, 323, 323, 934809181800954522, 1051462966866263174, 323, 323, 656069790481602578, 781669202108537450, 323, 323, 629092173190723722, 754700380902316746, 323, 323, 447, 447, 323, 323, 1159795649014037130, 1307877874330303726, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1084
  | decide +kernel

theorem ok_root_8_9_6_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.l suffix1084 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.l ([3521812852141356446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_8_9_6_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.r suffix1085 = some suffix1093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.r ([0, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1093
  | decide +kernel

theorem ok_root_8_9_6_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.l suffix1093 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.l T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.l ([3044370329259480682] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_8_9_6_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.r suffix1094 = some suffix1108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.l T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.r ([0, 323, 323, 323, 1114847613661993746, 1271937038216256870, 323, 323, 323, 323, 323, 323, 323, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix1108
  | decide +kernel

theorem ok_root_8_9_6_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.l suffix1108 = some suffix1121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.l ([0, 3868819549975833830, 323, 323, 323, 323, 323, 21, 323, 1063, 323, 1063, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1121
  | decide +kernel

theorem ok_root_8_9_6_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.r suffix1121 = some suffix1135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.l T3_8.r.l T4_9.l.l T5_6.l.r ([0, 3369078149213589006, 323, 323, 323, 323, 323, 323, 3967827436731694406, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1135
  | decide +kernel

theorem ok_root_8_9_6_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.l suffix1135 = some suffix1164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.l ([0, 2775453218946636242, 2927691597742214702, 2001247499838511730, 2135779343820553478, 1063, 2108858901100715430, 4610044375811343362, 4609736864235582694, 1686831138317801146, 4312297644698375518, 1063, 1063, 1063, 4168568823277950710, 4607216698135095530, 3841578067518672110, 2811108182213384874, 2954440516991671910, 1063, 2963509288788254598, 1063, 1063, 2551100071722619970, 4609085945340802350, 1063, 1063, 1063, 1063] ++ tail) = some tail from by
      intro tail
      rfl) suffix1164
  | decide +kernel

theorem ok_root_8_9_6_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.r suffix1164 = some suffix1194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.l T3_8.r.l T4_9.l.r T5_6.l.r ([0, 2918446508319444974, 2837530844881596350, 2279340377327628134, 2405291306568454142, 2873656622320365566, 2261431531883921390, 4609345871250511390, 2693582971551649590, 3956117599884396286, 2117272363142074262, 323, 2675726782457401206, 1937783687668833718, 2099381058369998846, 3508311591703948934, 3314700745099996974, 2918340878338207614, 2891319014059913198, 3553400278493785918, 2909456755615846398, 2873480442929901566, 4608966849539200514, 3368858255478083166, 447, 2819261686234378198, 1063, 3342003654632189598, 1063, 2792451048698859518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1194
  | decide +kernel

theorem ok_root_8_9_6_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.l suffix1194 = some suffix1195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.l ([4610267413010659106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1195
  | decide +kernel

theorem ok_root_8_9_6_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.r suffix1195 = some suffix1196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.l T3_8.r.r T4_9.l.l T5_6.l.r ([4609849851328616678] ++ tail) = some tail from by
      intro tail
      rfl) suffix1196
  | decide +kernel

theorem ok_root_8_9_6_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.l suffix1196 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.l ([0, 1063, 1063, 1063, 1063, 1063, 1063] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_8_9_6_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.r suffix1203 = some suffix1216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.l T3_8.r.r T4_9.l.r T5_6.l.r ([0, 1063, 2666886580120989614, 1063, 2099574417847922686, 1063, 1063, 1063, 1063, 1063, 1063, 1063, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix1216
  | decide +kernel

theorem ok_root_8_9_6_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.l suffix1216 = some suffix1245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.l ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1245
  | decide +kernel

theorem ok_root_8_9_6_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.r suffix1245 = some suffix1278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.r T3_8.r.l T4_9.l.l T5_6.l.r ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1278
  | decide +kernel

theorem ok_root_8_9_6_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.l suffix1278 = some suffix1311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.l ([0, 323, 323, 447, 447, 323, 323, 1444515870167536590, 1063, 323, 323, 447, 323, 323, 323, 1274130807337922566, 323, 447, 323, 447, 403, 323, 323, 1063, 1063, 323, 323, 447, 323, 323, 323, 1063, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1311
  | decide +kernel

theorem ok_root_8_9_6_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.r suffix1311 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.l.v).add T4_9.l.r.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.r T3_8.r.l T4_9.l.r T5_6.l.r ([0, 323, 323, 447, 447, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 447, 447, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_8_9_6_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.l suffix1344 = some suffix1351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.l ([0, 323, 323, 323, 323, 323, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1351
  | decide +kernel

theorem ok_root_8_9_6_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.r suffix1351 = some suffix1375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.l.v).add T5_6.l.r.v) T1_10.r.r T2_1.r.r T3_8.r.r T4_9.l.l T5_6.l.r ([0, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 323, 19] ++ tail) = some tail from by
      intro tail
      rfl) suffix1375
  | decide +kernel

theorem ok_root_8_9_6_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.l suffix1375 = some suffix1400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_8.r.r.v).add T4_9.l.r.v).add T5_6.l.l.v) T1_10.r.r T2_1.r.r T3_8.r.r T4_9.l.r T5_6.l.l ([0, 323, 323, 1063, 1063, 1063, 323, 323, 1063, 323, 323, 323, 1063, 323, 1063, 1063, 323, 1063, 323, 323, 1063, 323, 323, 1063, 323] ++ tail) = some tail from by
      intro tail
      rfl) suffix1400
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
