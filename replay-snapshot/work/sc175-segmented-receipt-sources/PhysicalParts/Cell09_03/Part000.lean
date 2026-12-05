import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell09_03
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_3.v).add v.v) T1_9 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([936220953200384570, 8204952902625226, 8540324945339898, 0, 0, 1291662276437170058, 1301536304350784450, 17, 8362913402701850, 8759892330882274, 0, 0, 13, 3562866270760642178, 2947443087463399430, 13, 2622713461092866078, 3245014759173656582, 0, 0, 976181604518998954, 0, 8909336020594966, 8556204027340610] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix24 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1589722947087719282, 729580734820530266, 189150820182041142, 0, 1327673481346221250, 0, 1723779141844026970, 1472673269343373954, 1044832717720291122, 1080862833311023638, 1679244522840170630, 0, 1822660421729805386, 2281482225568327202, 13, 2974183097784207026, 2399094150519250950, 2695602285407027454, 3045418507164074990, 3278954776794425010, 0, 0, 3565717737893037810, 9, 2875121636903518214, 0, 13, 2964965041983743186, 2533322959924846598, 2695716634859454510, 3536266885721776942, 3118737610712612870, 2641356212182771130, 3118350727411520586, 0, 3091689949848643314, 2957505748363739646, 0, 0, 0, 3546570736022552582, 4132434330547699718, 2894163834684473350, 3101601855690940422, 4257970715136471046, 4609497132024271094, 1, 3736379519296245766, 3464749434790692322, 9, 3452127247839899654, 3628013412433318406, 4446304153764754522, 4293541959571265026, 4258067583447355398, 4600551651047108870, 0, 3417297645396738054, 4609795662081159934, 4133012279823626246, 9, 3565182275730359482, 9, 4609813408525505294, 4537984083283473650, 2713668330277422946, 9, 0, 9, 9, 3915380551698609858, 0, 9, 9, 9, 9, 0, 3899876325350257310, 0, 9, 4457776385082930118, 9, 3057255019489621378, 0, 2254811682740592646, 2650899292120252422, 2155777148251640238, 2812994392841048070, 0, 2390355034746830854, 2751636893633667078, 1903939625549119494, 0, 1, 2732420872834105350, 1, 2768116027532845062, 2975545269559099398, 1, 2579325105509572614, 1, 3700368486027218950, 1, 0, 2876795262093983750, 3435033954119196678, 3300257071687753734, 3873040386212397062, 2723717086921965574, 4105990879359553542, 4610802179303665766, 3389989341998514182, 3674010190462676998, 2498207466855677958, 2786802356580007942, 1, 2371993094786467034, 2543173246911121194, 1337199400311730182, 1814456891807245370, 0, 3001802572176740918, 3055968316006859906, 2714451410877849606, 4231090309099941950, 4258252085906010734, 3673364772049817606, 9, 9, 3564645430588880098, 0, 3092146139800888914, 9, 3003169638792089726, 3066228082343773134, 4159357156790604922, 4060453538956375578, 4142072714338512902, 4502698539087819062, 9, 3754623190839881734, 9, 9, 9, 3564768180754085458, 9, 2498572752520466438, 2913351650611098062, 3245629875615314102, 3209653129304843254, 2831518299621056518, 3201213389853667334, 0, 571919998566318086, 0, 1697072731510497286, 1967921314248683526, 99076574257513658, 297234699677996006, 990681973312522674, 1445211283521984802] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix185 = some suffix232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 1963567733000209398, 2858556672596420154, 2516480617871665778, 2516683065450391610, 2526086415309014066, 2417622643502850054, 2822142166039127066, 0, 4187305320818431418, 3529196016067966986, 0, 0, 4285598933599408134, 4484415773741150950, 3771573415857067402, 3628002889763747626, 0, 3980386029293728574, 3736835999540057714, 3673811752517711794, 3845515534355387390, 3574965305454761602, 3736562728823207594, 3601621866142684570, 3773318718767665462, 0, 0, 0, 3380762652341006342, 4034429843465285638, 3282118317580595206, 3970663850314764518, 3826794098144810114, 3191875461981777926, 3800471480899203286, 4051744333928084786, 3628601668334391950, 3408211203228733446, 0, 3381838287562674870, 0, 3084487368317186054, 2030705623426856130, 1445651956259820158, 2066268227942361298] ++ tail) = some tail from by
      intro tail
      rfl) suffix232
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix232 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 2489416045668867230, 2003537952222920150, 0, 0, 0, 2219173369504877686, 9, 2669947049260113494, 2273375203944844430, 2741573256783875326, 2471282615430728634, 2705746692595223530, 0, 1994037703609002890, 9, 2543458879415208618, 0, 9, 9, 9, 0, 9, 0, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix261 = some suffix351 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 5, 2417394104418703890, 0, 0, 0, 5, 5, 3093425653739953494, 3529373365343099362, 0, 2463027834315381966, 2462807708652035198, 1958211251089066922, 3255098750128888218, 2318544236830365866, 2994575254610853166, 2435821303849950210, 3493670118028745042, 0, 3538973587060825462, 3102335941118172542, 3030031919037193502, 3853588488960088698, 4357956350559394730, 3408721135766871414, 3808666472922749474, 0, 2480637208819821622, 2048159926535703434, 9, 9, 3511821529027648074, 2408307919445928202, 3398866118231636602, 2489148064474548586, 2904274391846730950, 2435671607060155346, 2859035956584926326, 9, 3773003194108484042, 3318492157543119098, 4214522988130736826, 3201081568580905298, 3574111433081754850, 4149595325054589042, 4609095170976772894, 3129015196765395314, 4610624316185867514, 4609886201401471598, 0, 2156555155805505578, 0, 2111263089287072578, 9, 2516429121213098138, 3663857961054175238, 3363378435552839234, 3844221252027424774, 0, 0, 0, 4041658306801026926, 4607963992580720794, 4608443675571922050, 4608496137893291578, 0, 4609270075039810238, 4609146688620258198, 0, 2903311700698695810, 4501061272185823238, 3381001012786448058, 4213278797599973382, 4609657042186510398, 0, 4168523888309388322, 3379582092192065634, 3416296984902010842, 0, 0, 3636473426835968006, 3779421694472366066, 3734491251985131682, 3672712288122861610, 0, 0, 4203574718227280630, 3698508430827319310, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix351
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix351 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4608839888102519270, 0, 0, 4608096061958521986, 4609463450872545558, 3934345761477206998, 3979399221087716602, 3601695003894195006, 3877754537937379982, 3780218729746998014, 2290620412468835310, 0, 0, 3404727789775041578, 3508310126491067842, 3734769690763060370, 0, 0, 3134511811792971474] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix370 = some suffix392 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([4608514113535139958, 4608645706987684302, 4528636598063415702, 4528653975500849982, 3574470941371638946, 3583328607044732450, 3264650194120135142, 3192188168781284530, 2589268572114014214, 2751697611578572958, 2138935478897623046, 2323864807112651110, 2729188748200005702, 2766382692351860742, 2352004034145023154, 2747203119417234866, 2720181384893256922, 2846282123318150234, 3188617483093958662, 2289036794542421234, 2675145345124947434, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix392
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix392 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 4330495958054699014, 4609745505635549414, 3898457607457088690, 0, 0, 3218862045993379386, 9, 2246238932070215686, 1831880734524551174, 1896012849457467854, 2004002946860528606, 1125484035246649606, 1264359213844740442, 1143657296098242566, 756603192329187734, 8439995383437698, 7591233614207106, 0, 0, 2413936318883230694, 9, 7020702850299874, 4844692944361122, 0, 5, 1612998069668804294, 2199929261680996830, 0, 9, 2404929495568234954, 0, 779192011457558570, 1784118799398598234, 0, 3251605867189035990, 0, 1143921082495019018, 0, 1297759960879056590, 9, 3778527040837080714, 9, 3080469596282726346, 0, 3670440708624781614, 0, 3869798149676138614, 9, 4318958720993051278, 9, 3404728442877404434, 3134686970520118866, 0, 9, 3162378308302763634, 3253605230442496654, 3689395603254076070, 2893758220249137654, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_3.v).add T3_8.v).add v.v) T1_9 T2_3 T3_8 v L5

noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_3.v).add T3_8.v).add T4_0.v).add v.v) T1_9 T2_3 T3_8 T4_0 v

theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix453 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_0 ([0, 3089477280515619466, 0, 2810254498080234758, 2720744966312696942, 3089512670697626718, 1891934053804949366, 1883669308987416078, 2495591690648165742, 2865211444314512322, 3081103416664005490, 17, 0, 17, 3634412478878284098, 3517319029977840002, 17, 3967678627911452410, 17, 17, 2918340407422725002, 0, 3098484650684537682, 3332671557238635354, 3242599701321562834, 3386714803950582466, 2359930182758432334, 0, 87, 87, 2666139524509343278, 87, 87, 87, 1990942876762243022, 2018430023731519214, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 2810632292270087486, 87, 87, 87, 2369561098052443694, 2360931680102915454, 87, 87, 87, 87, 87, 87, 87, 87, 2936355304290155630, 3044441610076093678, 3359693248499419530, 0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 17, 3670441352775047410, 2846283457260497906, 0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 3188556685703916266, 3463276014544296610, 17, 3225156298316192602, 3458912788074732402, 2792573878969310590, 2712212116344937550, 3081058934061014022, 17, 3778597606729456258, 3697462710561479266, 3134513190374022342, 3180208116918655954, 3359693060065213362, 3517477063739055010, 3553347990070950610, 17, 3323865977011051574, 3535465073961081778] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_8_0_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.l T4_0.l T5_1.l suffix605 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.l T4_0.l T5_1.l ([2874298109305821546] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_8_0_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.l T4_0.l T5_1.r suffix606 = some suffix607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.l T4_0.l T5_1.r ([2650072023027423338] ++ tail) = some tail from by
      intro tail
      rfl) suffix607
  | decide +kernel

theorem ok_root_8_0_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.l T4_0.r T5_1.l suffix607 = some suffix607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.l T4_0.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix607
  | decide +kernel

theorem ok_root_8_0_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.l T4_0.r T5_1.r suffix607 = some suffix607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.l T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix607
  | decide +kernel

theorem ok_root_8_0_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.r T4_0.l T5_1.l suffix607 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.r T4_0.l T5_1.l ([0, 5, 2604306079647013778, 2523759732116691698, 5, 5, 1893282721837358302, 1893739543471856662, 5, 5, 2757568886747437898, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_8_0_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.r T4_0.l T5_1.r suffix619 = some suffix620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.r T4_0.l T5_1.r ([2074174074430429634] ++ tail) = some tail from by
      intro tail
      rfl) suffix620
  | decide +kernel

theorem ok_root_8_0_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.r T4_0.r T5_1.l suffix620 = some suffix621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.l T3_8.r T4_0.r T5_1.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix621
  | decide +kernel

theorem ok_root_8_0_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.r T4_0.r T5_1.r suffix621 = some suffix622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.l T3_8.r T4_0.r T5_1.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix622
  | decide +kernel

theorem ok_root_8_0_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.l T4_0.l T5_1.l suffix622 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.l T4_0.l T5_1.l ([0, 3976835078205479042, 3716575487741581226, 3769520442130692370, 3913969435626444898, 4598304957618877690, 4104082443803178154, 4129808103141922482, 3563048995175537090, 9, 4139210397200824322, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_8_0_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.l T4_0.l T5_1.r suffix634 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.l T4_0.l T5_1.r ([3474177137102468282] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_8_0_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.l T4_0.r T5_1.l suffix635 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.l T4_0.r T5_1.l ([3715477680477738922] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_8_0_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.l T4_0.r T5_1.r suffix636 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.l T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_8_0_1_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.l suffix637 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.l ([0, 87, 87, 3535438780280347394, 3472810134340639370, 87, 87, 87, 307, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 3378208299756296962, 3333479840488626858, 87, 87, 87, 5, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_8_0_1_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.r suffix670 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.r ([3181170302000306498] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_8_0_1_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.l suffix671 = some suffix672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.l ([3517547552859757178] ++ tail) = some tail from by
      intro tail
      rfl) suffix672
  | decide +kernel

theorem ok_root_8_0_1_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.r suffix672 = some suffix673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.r ([3369693329783527834] ++ tail) = some tail from by
      intro tail
      rfl) suffix673
  | decide +kernel

theorem ok_root_8_0_1_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.l suffix673 = some suffix706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.l ([0, 87, 87, 87, 307, 87, 87, 2063927175349804526, 2091335243209383214, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 5, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix706
  | decide +kernel

theorem ok_root_8_0_1_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.r suffix706 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.r ([0, 307, 307, 307, 307, 307, 307, 307, 307, 87, 307, 87, 307, 87, 307, 87, 307, 87, 307, 307, 307, 307, 5, 307, 87, 87, 87, 307, 87, 87, 87, 307] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_8_0_1_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.l suffix738 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.l ([2901196415361358778] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_8_0_1_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.r suffix739 = some suffix740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.r ([2802815774605974218] ++ tail) = some tail from by
      intro tail
      rfl) suffix740
  | decide +kernel

theorem ok_root_8_0_1_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.l suffix740 = some suffix773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix773
  | decide +kernel

theorem ok_root_8_0_1_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.r suffix773 = some suffix804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.r ([0, 87, 307, 87, 307, 87, 87, 87, 307, 87, 307, 87, 4203442573711361122, 87, 87, 87, 87, 87, 307, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix804
  | decide +kernel

theorem ok_root_8_0_1_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.l suffix804 = some suffix805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.l ([4156829658140538866] ++ tail) = some tail from by
      intro tail
      rfl) suffix805
  | decide +kernel

theorem ok_root_8_0_1_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.r suffix805 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.r ([4139676332433127090] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_8_0_1_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.l suffix806 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_8_0_1_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.r suffix839 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_8_0_1_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.l suffix872 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.l ([0, 87, 87, 3634412581626206706, 3904628207646947778, 87, 87, 1215, 1215, 87, 87, 1215, 1215, 87, 87, 1215, 1215, 87, 87, 3679448380754541266, 3733746276777335426, 87, 87, 1215, 3387320863190686506, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_8_0_1_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.r suffix905 = some suffix938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.r ([0, 87, 307, 4040043458981796170, 3905541765159016634, 87, 307, 3527116783339182674, 3482603484929333698, 87, 3879280226283042386, 4571467777160091338, 4175968445307385458, 87, 87, 215, 215, 87, 3500758440588933482, 5, 5, 87, 87, 5, 5, 87, 87, 87, 3959751854526830618, 87, 87, 87, 3680814421803964642] ++ tail) = some tail from by
      intro tail
      rfl) suffix938
  | decide +kernel

theorem ok_root_8_0_1_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.l suffix938 = some suffix939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.l ([3135668705032149666] ++ tail) = some tail from by
      intro tail
      rfl) suffix939
  | decide +kernel

theorem ok_root_8_0_1_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.r suffix939 = some suffix940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_0.l.l T5_1.l.r ([3082117575543364122] ++ tail) = some tail from by
      intro tail
      rfl) suffix940
  | decide +kernel

theorem ok_root_8_0_1_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.l suffix940 = some suffix941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.l ([3315377721399319250] ++ tail) = some tail from by
      intro tail
      rfl) suffix941
  | decide +kernel

theorem ok_root_8_0_1_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.r suffix941 = some suffix942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.l T4_0.l.r T5_1.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix942
  | decide +kernel

theorem ok_root_8_0_1_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.l suffix942 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.l ([2667716504560081802] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_8_0_1_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.r suffix943 = some suffix944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_0.l.l T5_1.l.r ([2650141378385812218] ++ tail) = some tail from by
      intro tail
      rfl) suffix944
  | decide +kernel

theorem ok_root_8_0_1_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.l suffix944 = some suffix945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.l ([2964505865584909162] ++ tail) = some tail from by
      intro tail
      rfl) suffix945
  | decide +kernel

theorem ok_root_8_0_1_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.r suffix945 = some suffix946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.l T3_8.r.r T4_0.l.r T5_1.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix946
  | decide +kernel

theorem ok_root_8_0_1_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.l suffix946 = some suffix947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.l ([3698358830514575714] ++ tail) = some tail from by
      intro tail
      rfl) suffix947
  | decide +kernel

theorem ok_root_8_0_1_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.r suffix947 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_0.l.l T5_1.l.r ([3536963047799355514] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_8_0_1_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.l suffix948 = some suffix949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.l ([3814916468726831570] ++ tail) = some tail from by
      intro tail
      rfl) suffix949
  | decide +kernel

theorem ok_root_8_0_1_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.r suffix949 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.l T4_0.l.r T5_1.l.r ([3743509150185822474] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_8_0_1_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.l suffix950 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_8_0_1_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.r suffix983 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_0.l.l T5_1.l.r ([3145536740807219642] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_8_0_1_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.l suffix984 = some suffix985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.l ([3405598921236421290] ++ tail) = some tail from by
      intro tail
      rfl) suffix985
  | decide +kernel

theorem ok_root_8_0_1_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.r suffix985 = some suffix986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_3.r.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_3.r.r T3_8.r.r T4_0.l.r T5_1.l.r ([3343141627379063282] ++ tail) = some tail from by
      intro tail
      rfl) suffix986
  | decide +kernel

theorem ok_root_8_0_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.r T4_0.l T5_1.l suffix636 = some suffix986 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_3.r T3_8.r T4_0.l T5_1.l suffix637 = some suffix986
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix938)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix740)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix671)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
            · exact ok_root_8_0_1_b12_b0
            · exact ok_root_8_0_1_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix672)
            · exact ok_root_8_0_1_b12_b2
            · exact ok_root_8_0_1_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix706)
            · exact ok_root_8_0_1_b12_b4
            · exact ok_root_8_0_1_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_0_1_b12_b6
            · exact ok_root_8_0_1_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix773)
            · exact ok_root_8_0_1_b12_b8
            · exact ok_root_8_0_1_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
            · exact ok_root_8_0_1_b12_b10
            · exact ok_root_8_0_1_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
            · exact ok_root_8_0_1_b12_b12
            · exact ok_root_8_0_1_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix905)
            · exact ok_root_8_0_1_b12_b14
            · exact ok_root_8_0_1_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix946)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix939)
            · exact ok_root_8_0_1_b12_b16
            · exact ok_root_8_0_1_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix941)
            · exact ok_root_8_0_1_b12_b18
            · exact ok_root_8_0_1_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_8_0_1_b12_b20
            · exact ok_root_8_0_1_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix945)
            · exact ok_root_8_0_1_b12_b22
            · exact ok_root_8_0_1_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix947)
            · exact ok_root_8_0_1_b12_b24
            · exact ok_root_8_0_1_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
            · exact ok_root_8_0_1_b12_b26
            · exact ok_root_8_0_1_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
            · exact ok_root_8_0_1_b12_b28
            · exact ok_root_8_0_1_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix985)
            · exact ok_root_8_0_1_b12_b30
            · exact ok_root_8_0_1_b12_b31

theorem ok_root_8_0_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.r T4_0.l T5_1.r suffix986 = some suffix1002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.r T4_0.l T5_1.r ([0, 3037635106358687890, 3253219263002974466, 2470665162332428802, 2731320503775009322, 3474633241154975210, 3771282066739115554, 3056202855570257730, 2984400073352230650, 3370936409753311106, 3200247803750799138, 9, 5, 9, 3064920075812575474, 3316647168416160098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1002
  | decide +kernel

theorem ok_root_8_0_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.r T4_0.r T5_1.l suffix1002 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_3.r T3_8.r T4_0.r T5_1.l ([0, 3517319167592389250, 5, 5, 5, 3841578035854424202, 4373002363271755642, 3814556515466263010, 3851279397029943522, 5, 5, 5, 3571775122752674522, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_8_0_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.r T4_0.r T5_1.r suffix1016 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_3.r T3_8.r T4_0.r T5_1.r ([0, 5, 3717045726530779114, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_8_0_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.l T4_0.l T5_1.l suffix1020 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.l T4_0.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_8_0_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.l T4_0.l T5_1.r suffix1020 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.l T4_0.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_8_0_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.l T4_0.r T5_1.l suffix1020 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.l T4_0.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_8_0_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.l T4_0.r T5_1.r suffix1020 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.l T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_8_0_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.r T4_0.l T5_1.l suffix1020 = some suffix1021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.r T4_0.l T5_1.l ([2622795166548761306] ++ tail) = some tail from by
      intro tail
      rfl) suffix1021
  | decide +kernel

theorem ok_root_8_0_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.r T4_0.l T5_1.r suffix1021 = some suffix1021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.r T4_0.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1021
  | decide +kernel

theorem ok_root_8_0_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.r T4_0.r T5_1.l suffix1021 = some suffix1021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.l T3_8.r T4_0.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1021
  | decide +kernel

theorem ok_root_8_0_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.r T4_0.r T5_1.r suffix1021 = some suffix1021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.l T3_8.r T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1021
  | decide +kernel

theorem ok_root_8_0_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.l T4_0.l T5_1.l suffix1021 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.l T4_0.l T5_1.l ([3607891391687956962] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_8_0_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.l T4_0.l T5_1.r suffix1022 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.l T4_0.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_8_0_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.l T4_0.r T5_1.l suffix1022 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.l T4_0.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_8_0_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.l T4_0.r T5_1.r suffix1022 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.l T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_8_0_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.r T4_0.l T5_1.l suffix1022 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.r T4_0.l T5_1.l ([0, 2775838002688039754, 3414873989279914538, 9, 3063953772133751522, 3064384248359164514, 3252705137793178338, 3208086535199005298] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_8_0_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.r T4_0.l T5_1.r suffix1030 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.r T4_0.l T5_1.r ([3046677798786701786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_8_0_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.r T4_0.r T5_1.l suffix1031 = some suffix1032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_3.r T3_8.r T4_0.r T5_1.l ([3261686326449150626] ++ tail) = some tail from by
      intro tail
      rfl) suffix1032
  | decide +kernel

theorem ok_root_8_0_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.r T4_0.r T5_1.r suffix1032 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_3.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_3.r T3_8.r T4_0.r T5_1.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_03
