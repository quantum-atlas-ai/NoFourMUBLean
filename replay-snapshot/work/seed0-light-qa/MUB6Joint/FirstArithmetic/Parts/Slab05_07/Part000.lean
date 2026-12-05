import MUB6Joint.FirstArithmetic.Parts.Slab05_07.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_5.v).add T2_7.v).add v.v) T1_5 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2100862711456215046, 3154712992313401350, 1, 0, 1328270358995517446, 0, 1688197856958619654, 13, 0, 17, 0, 17, 972776942251229286, 17, 1562747750197212102, 1, 17, 17, 630503670883238342, 1328560831206241522, 17, 2103178940826375602, 2310089994907123718, 1310547247721616578, 0, 0, 1544127499859636230, 5, 13, 1778551762173564058, 2571554963520663662, 2337128979426710978, 2489882274038497286, 1823491653688693842, 2452618747102369434, 2399687299177650122, 2886349943249354758, 3701956291049773430, 2193021846217160130, 1886355520515409818, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix42 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([3806270902891311110, 3380270380838862854, 4006393127080058886, 3538036555496108038, 2985357070308040710, 0, 3371597723058112434, 9, 4014143616726952250] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix51 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([4024108655685283846, 4501911342444142598, 4249402182970585094, 4139721210557278642, 4040694520436176834] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix56 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4608538770260587022] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix57 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([21, 4608547626847564366] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix59 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4607453270362505798, 4608584167836648530, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix62 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_7.v).add T3_7.v).add v.v) T1_5 T2_7 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix65 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix65 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix65 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([0, 0, 3451896560474134754, 3129153885353013566, 0, 3763568086443660538, 3335199017686996554, 3683070984748626118, 3200557522444055286, 3460938687024460898, 3146109286585725390, 0, 0, 3199220473354574202, 3009414426751695362, 9, 3116498026197653342, 0, 3028479726449080074, 2757657290834999138, 2839768647398626310, 2451905372370236522, 9, 9, 9, 9, 5, 5, 2866429193845994190, 5, 5, 9, 9, 0, 2360641659810609002, 2010016309751837922, 2739889191519860570, 2468921625009976898, 2560097247714596186, 2199237922815734866, 5, 5, 2676891547961652266, 5, 0, 0, 9, 3018681394218579810, 9, 0, 9, 9, 0, 9, 2847940587183379922, 9, 9, 9, 9, 9, 9, 5, 9, 2811982133415900070, 9, 9, 4391508305202115562, 2082064562026182498, 2380111154207274986, 0, 1532339882439997634, 2406121953346712842, 0, 2586085670384563134, 2388371635489993310, 3054956933233504742, 2730209766948204574, 2947222600494870734, 2568533204872753158, 2568269029663830638, 3144747223456150110, 3001027992618004822, 2757367592526991366, 1947220723646853350, 2343300085602841478] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

noncomputable def run_root_7_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_7.v).add T4_3.v).add v.v) T1_5 T2_7 T3_7 T4_3 v

theorem ok_root_7_3_0 : run_root_7_3 T5_0 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_3_1 : run_root_7_3 T5_1 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_3_2 : run_root_7_3 T5_2 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_3_3 : run_root_7_3 T5_3 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_3_4 : run_root_7_3 T5_4 suffix150 = some suffix150 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix150
  | decide +kernel

theorem ok_root_7_3_5 : run_root_7_3 T5_5 suffix150 = some suffix237 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_5 ([0, 0, 3173068310115162914, 2570033668017241294, 4232767929455564018, 0, 3381389685929252850, 0, 9, 9, 3736844263056972026, 3461799608302721418, 9, 9, 3530009049081968650, 3227977972345649306, 9, 9, 9, 9, 9, 9, 4276405723329459602, 4032851107439965682, 13, 3501724671517128818, 4393869006977627118, 4105252032330331234, 3637509925031941882, 3466091896001001306, 9, 9, 3944137457984493266, 9, 2471460252238838266, 2129257048452062114, 3039767385943831634, 0, 3764003913954313394, 9, 3309658620998510362, 2985144717612525482, 3611145770191446974, 9, 3075779763192268322, 2724279450709092018, 9, 9, 9, 9, 9, 9, 9, 4304158100819874406, 4078626657982649006, 3773264426195449162, 3390067547159131618, 4106321259941941526, 3862814996718866774, 3539543996738819006, 3138372275808302162, 9, 9, 3791261807934846442, 3556819892801255002, 9, 9, 3629361340674651386, 3390442192717919602, 2111735231910647914, 1535380281064683914, 9, 2624609567760620218, 9, 2354719208769124706, 2938968756270921546, 13, 2858699760712283146, 2552020309335078130, 13, 1876879703038490578, 2903710003242202586, 2390597871448619066, 1282729853199432002, 0, 5, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix237
  | decide +kernel

theorem ok_root_7_3_6_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.l T3_7.l T4_3.l T5_6.l suffix238 = some suffix247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.l T3_7.l T4_3.l T5_6.l ([0, 2812270892379700106, 2469408506453244982, 2200308039192157774, 1704297139649003206, 9, 2704352082356476610, 2605905281539079130, 2353361101455129622] ++ tail) = some tail from by
      intro tail
      rfl) suffix247
  | decide +kernel

theorem ok_root_7_3_6_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.l T3_7.l T4_3.l T5_6.r suffix247 = some suffix254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.l T3_7.l T4_3.l T5_6.r ([0, 5, 5, 2487704611867466522, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix254
  | decide +kernel

theorem ok_root_7_3_6_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.l T3_7.l T4_3.r T5_6.l suffix254 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.l T3_7.l T4_3.r T5_6.l ([1291143607104830974] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_7_3_6_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.l T3_7.l T4_3.r T5_6.r suffix255 = some suffix256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.l T3_7.l T4_3.r T5_6.r ([799355939944660318] ++ tail) = some tail from by
      intro tail
      rfl) suffix256
  | decide +kernel

theorem ok_root_7_3_6_b4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.l T3_7.r.l T4_3.l.l T5_6.l.l suffix257 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.l T3_7.r.l T4_3.l.l T5_6.l.l ([0, 9, 3528017958078953338, 3155185681202616890, 2731319808413924130, 9, 3289793877564257858, 2542881506963376762, 1641353247169727406, 9, 9, 9, 9, 9, 9, 9, 9, 5, 5, 5, 5, 3762539055657514194, 5, 3082855391738984410, 5, 5, 5, 9, 5, 9, 9, 9, 3281251578454898682] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_7_3_6_b4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.l T3_7.r.l T4_3.l.l T5_6.l.r suffix290 = some suffix323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.l T3_7.r.l T4_3.l.l T5_6.l.r ([0, 3027463486193006538, 5, 2109172634888436626, 5, 2856657163374294602, 2117297605326141098, 1560208992972569426, 717209580576177090, 9, 5, 9, 5, 9, 9, 9, 2046879364858722906, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix323
  | decide +kernel

theorem ok_root_7_3_6_b4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.l T3_7.r.l T4_3.l.r T5_6.l.l suffix323 = some suffix355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.l T3_7.r.l T4_3.l.r T5_6.l.l ([0, 2308877666070650158, 1677986733037190942, 1, 1, 1877275474321202614, 953685947507908582, 1116079074359381766, 512284823930355710, 9, 9, 2309295480555887878, 1921893553491304030, 9, 9, 2021645646199586230, 1445176131978559350, 2497351552092347162, 5, 13, 1, 2245554593016429306, 1749727977798630330, 1615191383297309806, 1043014328354717150, 3011272082248653450, 5, 2155482600489647222, 2930647093254847050, 2588092226944891666, 2228041571733134266, 1858640849072078038] ++ tail) = some tail from by
      intro tail
      rfl) suffix355
  | decide +kernel

theorem ok_root_7_3_6_b4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.l T3_7.r.l T4_3.l.r T5_6.l.r suffix355 = some suffix356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.l T3_7.r.l T4_3.l.r T5_6.l.r ([1114880008788114638] ++ tail) = some tail from by
      intro tail
      rfl) suffix356
  | decide +kernel

theorem ok_root_7_3_6_b4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.l T3_7.r.r T4_3.l.l T5_6.l.l suffix356 = some suffix389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.l T3_7.r.r T4_3.l.l T5_6.l.l ([0, 9, 9, 1183, 1183, 9, 9, 2282742330050651978, 1579996551263905778, 9, 9, 9, 9, 9, 9, 9, 9, 3744912080126341886, 3289521156301779846, 1291, 1183, 3619260372164178206, 3145837483372048758, 1706210925716960402, 1831423236693076238, 9, 9, 9, 3074420680922109698, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix389
  | decide +kernel

theorem ok_root_7_3_6_b4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.l T3_7.r.r T4_3.l.l T5_6.l.r suffix389 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.l T3_7.r.r T4_3.l.l T5_6.l.r ([0, 2514964850899940482, 1595241645886928042, 844885118705965682, 6310089811671778, 2101276401267512046, 1307860281907803110, 206153211830311162, 6978898041407834, 9, 9, 9, 9, 9, 9, 9, 9, 5, 5, 5, 5, 2568770196365898254, 5, 1299273435423176290, 5, 9, 5, 2704747537176180554, 5, 9, 9, 2407932672450688562, 1713859807334626922] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_7_3_6_b4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.l T3_7.r.r T4_3.l.r T5_6.l.l suffix422 = some suffix455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.l T3_7.r.r T4_3.l.r T5_6.l.l ([0, 1418454374470905038, 314879299611270902, 387278967166201854, 8335188449488838, 1125897081054563154, 8995989682285862, 279219823591067182, 8423815266979342, 9, 9, 1670831446042594718, 1035780107021422366, 9, 9, 1463666533474847862, 846673603543305662, 1822853978803665594, 1209824062793055090, 1124787206950829278, 232929345272471246, 1220190008657312234, 458449023360039642, 323911733178916222, 8053585060519294, 2723917243233196450, 2291308053913180778, 1949315373840243698, 1399849830871276902, 2445020028583876802, 1958438042544331138, 1499694299727821886, 756600507114986958] ++ tail) = some tail from by
      intro tail
      rfl) suffix455
  | decide +kernel

theorem ok_root_7_3_6_b4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.l T3_7.r.r T4_3.l.r T5_6.l.r suffix455 = some suffix456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.l T3_7.r.r T4_3.l.r T5_6.l.r ([628931346042976954] ++ tail) = some tail from by
      intro tail
      rfl) suffix456
  | decide +kernel

theorem ok_root_7_3_6_b4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.r T3_7.r.l T4_3.l.l T5_6.l.l suffix456 = some suffix457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.r T3_7.r.l T4_3.l.l T5_6.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix457
  | decide +kernel

theorem ok_root_7_3_6_b4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.r T3_7.r.l T4_3.l.l T5_6.l.r suffix457 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.r T3_7.r.l T4_3.l.l T5_6.l.r ([2506457684622178722] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_7_3_6_b4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.r T3_7.r.l T4_3.l.r T5_6.l.l suffix458 = some suffix459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.r T3_7.r.l T4_3.l.r T5_6.l.l ([2362974896121010922] ++ tail) = some tail from by
      intro tail
      rfl) suffix459
  | decide +kernel

theorem ok_root_7_3_6_b4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.r T3_7.r.l T4_3.l.r T5_6.l.r suffix459 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.r T3_7.r.l T4_3.l.r T5_6.l.r ([2065412303359474490] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_7_3_6_b4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.r T3_7.r.r T4_3.l.l T5_6.l.l suffix460 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.r T3_7.r.r T4_3.l.l T5_6.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_7_3_6_b4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.r T3_7.r.r T4_3.l.l T5_6.l.r suffix461 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.r T3_7.r.r T4_3.l.l T5_6.l.r ([2290557718831183970] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_7_3_6_b4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.r T3_7.r.r T4_3.l.r T5_6.l.l suffix462 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.l T2_7.l.r T3_7.r.r T4_3.l.r T5_6.l.l ([2066032118679968218] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_7_3_6_b4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.r T3_7.r.r T4_3.l.r T5_6.l.r suffix463 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.l T2_7.l.r T3_7.r.r T4_3.l.r T5_6.l.r ([1723437927691246146] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_7_3_6_b4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.l T3_7.r.l T4_3.l.l T5_6.l.l suffix464 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.l T3_7.r.l T4_3.l.l T5_6.l.l ([2605175378322389018] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_7_3_6_b4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.l T3_7.r.l T4_3.l.l T5_6.l.r suffix465 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.l T3_7.r.l T4_3.l.l T5_6.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_7_3_6_b4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.l T3_7.r.l T4_3.l.r T5_6.l.l suffix466 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.l T3_7.r.l T4_3.l.r T5_6.l.l ([1930153532187474546] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_7_3_6_b4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.l T3_7.r.l T4_3.l.r T5_6.l.r suffix467 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.l T3_7.r.l T4_3.l.r T5_6.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_7_3_6_b4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.l T3_7.r.r T4_3.l.l T5_6.l.l suffix468 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.l T3_7.r.r T4_3.l.l T5_6.l.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3416834590919095386, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_7_3_6_b4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.l T3_7.r.r T4_3.l.l T5_6.l.r suffix501 = some suffix533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.l T3_7.r.r T4_3.l.l T5_6.l.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix533
  | decide +kernel

theorem ok_root_7_3_6_b4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.l T3_7.r.r T4_3.l.r T5_6.l.l suffix533 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.l T3_7.r.r T4_3.l.r T5_6.l.l ([0, 5, 5, 1605990670348638962, 5, 1921401428677490650, 5, 1151531728196262618, 421728789450456066, 2849336027099691122, 5, 13, 5, 2669610096723490682, 2263921522055837706, 1904024291326351938, 1390552361063029578, 5, 5, 5, 5, 5, 5, 5, 13, 5, 13, 5, 5, 13, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_7_3_6_b4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.l T3_7.r.r T4_3.l.r T5_6.l.r suffix564 = some suffix565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.l T3_7.r.r T4_3.l.r T5_6.l.r ([1164454729917397258] ++ tail) = some tail from by
      intro tail
      rfl) suffix565
  | decide +kernel

theorem ok_root_7_3_6_b4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.r T3_7.r.l T4_3.l.l T5_6.l.l suffix565 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.r T3_7.r.l T4_3.l.l T5_6.l.l ([2875980727851931802] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_7_3_6_b4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.r T3_7.r.l T4_3.l.l T5_6.l.r suffix566 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.r T3_7.r.l T4_3.l.l T5_6.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_7_3_6_b4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.r T3_7.r.l T4_3.l.r T5_6.l.l suffix567 = some suffix568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.r T3_7.r.l T4_3.l.r T5_6.l.l ([2453072439505058474] ++ tail) = some tail from by
      intro tail
      rfl) suffix568
  | decide +kernel

theorem ok_root_7_3_6_b4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.r T3_7.r.l T4_3.l.r T5_6.l.r suffix568 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.r T3_7.r.l T4_3.l.r T5_6.l.r ([2128356548034951970] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_7_3_6_b4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.r T3_7.r.r T4_3.l.l T5_6.l.l suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.r T3_7.r.r T4_3.l.l T5_6.l.l ([2660124776885876394] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_7_3_6_b4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.r T3_7.r.r T4_3.l.l T5_6.l.r suffix570 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.r T3_7.r.r T4_3.l.l T5_6.l.r ([2380488664670009138] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_7_3_6_b4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.r T3_7.r.r T4_3.l.r T5_6.l.l suffix571 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.l.v) T1_5.l.r T2_7.l.r T3_7.r.r T4_3.l.r T5_6.l.l ([2111010360814205154] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_7_3_6_b4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.r T3_7.r.r T4_3.l.r T5_6.l.r suffix572 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.l.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_6.l.r.v) T1_5.l.r T2_7.l.r T3_7.r.r T4_3.l.r T5_6.l.r ([1786355943236172138] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_7_3_6_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.l T3_7.r T4_3.l T5_6.l suffix256 = some suffix573 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_5.l T2_7.l T3_7.r T4_3.l T5_6.l suffix257 = some suffix573
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix464)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix456)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix356)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix323)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix290)
            · exact ok_root_7_3_6_b4_b0
            · exact ok_root_7_3_6_b4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix355)
            · exact ok_root_7_3_6_b4_b2
            · exact ok_root_7_3_6_b4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix422)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix389)
            · exact ok_root_7_3_6_b4_b4
            · exact ok_root_7_3_6_b4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix455)
            · exact ok_root_7_3_6_b4_b6
            · exact ok_root_7_3_6_b4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix460)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix458)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix457)
            · exact ok_root_7_3_6_b4_b8
            · exact ok_root_7_3_6_b4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix459)
            · exact ok_root_7_3_6_b4_b10
            · exact ok_root_7_3_6_b4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix462)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix461)
            · exact ok_root_7_3_6_b4_b12
            · exact ok_root_7_3_6_b4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix463)
            · exact ok_root_7_3_6_b4_b14
            · exact ok_root_7_3_6_b4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix565)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix468)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix466)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix465)
            · exact ok_root_7_3_6_b4_b16
            · exact ok_root_7_3_6_b4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix467)
            · exact ok_root_7_3_6_b4_b18
            · exact ok_root_7_3_6_b4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix533)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix501)
            · exact ok_root_7_3_6_b4_b20
            · exact ok_root_7_3_6_b4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix564)
            · exact ok_root_7_3_6_b4_b22
            · exact ok_root_7_3_6_b4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix569)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix567)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
            · exact ok_root_7_3_6_b4_b24
            · exact ok_root_7_3_6_b4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix568)
            · exact ok_root_7_3_6_b4_b26
            · exact ok_root_7_3_6_b4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix571)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix570)
            · exact ok_root_7_3_6_b4_b28
            · exact ok_root_7_3_6_b4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix572)
            · exact ok_root_7_3_6_b4_b30
            · exact ok_root_7_3_6_b4_b31

theorem ok_root_7_3_6_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.l T3_7.r T4_3.l T5_6.r suffix573 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.l T3_7.r T4_3.l T5_6.r ([0, 1505524507337554586, 1041165872414063242, 636962479720627382, 195170324398996598, 1078280814778644594, 645495678352488618, 205100881249565418, 21, 2208824611447519698, 1694798965628729810, 1605720029523508146, 934235453903600646, 1911930246877853810, 1335012493168212026, 1164719264381098682, 547339439936895682, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2055781286177404778, 5, 1416656634733656506, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_7_3_6_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.l T3_7.r T4_3.r T5_6.l suffix603 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.l T3_7.r T4_3.r T5_6.l ([0, 773655968872267286, 250751087852650062, 152520255355223198, 7768265484753974, 1715040437699083574, 1345328192570539334, 1238002113804426318, 827744247825267838, 13, 826824434764479638, 836517445966494354, 475834390232955618, 1516279694025030806, 1516829149459643066, 1174200040269282066] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_7_3_6_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.l T3_7.r T4_3.r T5_6.r suffix619 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.l T3_7.r T4_3.r T5_6.r ([0, 1, 21, 737008468124237246, 1, 349963015107378294, 21, 124175984340499226, 5, 800032398023588682, 385349844111194970] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_7_3_6_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.r T3_7.l T4_3.l T5_6.l suffix630 = some suffix633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.r T3_7.l T4_3.l T5_6.l ([0, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix633
  | decide +kernel

theorem ok_root_7_3_6_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.r T3_7.l T4_3.l T5_6.r suffix633 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.r T3_7.l T4_3.l T5_6.r ([0, 5, 9, 5, 2425366279712037698, 5, 5, 9, 2767358797322410250, 9, 2452343991500544642] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_7_3_6_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.r T3_7.l T4_3.r T5_6.l suffix644 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.r T3_7.l T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_7_3_6_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.r T3_7.l T4_3.r T5_6.r suffix644 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.r T3_7.l T4_3.r T5_6.r ([2006182115803950490] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_7_3_6_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.r T3_7.r T4_3.l T5_6.l suffix645 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.l T2_7.r T3_7.r T4_3.l T5_6.l ([0, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_7_3_6_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.r T3_7.r T4_3.l T5_6.r suffix654 = some suffix687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.l T2_7.r T3_7.r T4_3.l T5_6.r ([0, 9, 2298887945340877058, 2227401487463709354, 1794809847380245226, 9, 2074007159984175122, 9, 1497845079706573370, 9, 9, 9, 9, 9, 9, 9, 9, 5, 5, 5, 5, 9, 2199870291830601602, 2065403661885503954, 1614762490460084738, 9, 2722393109663488154, 9, 5, 9, 9, 9, 2209404724090165682] ++ tail) = some tail from by
      intro tail
      rfl) suffix687
  | decide +kernel

theorem ok_root_7_3_6_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.r T3_7.r T4_3.r T5_6.l suffix687 = some suffix688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.l T2_7.r T3_7.r T4_3.r T5_6.l ([1804625479739447786] ++ tail) = some tail from by
      intro tail
      rfl) suffix688
  | decide +kernel

theorem ok_root_7_3_6_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.r T3_7.r T4_3.r T5_6.r suffix688 = some suffix704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.l T2_7.r T3_7.r T4_3.r T5_6.r ([0, 1795336985896188906, 1160171297741511814, 1498293027615554426, 773116962514287618, 9, 1930330848846273346, 9, 9, 1858360537134111798, 5, 1534312624814947178, 1034140731108752274, 5, 9, 1822323493777767170] ++ tail) = some tail from by
      intro tail
      rfl) suffix704
  | decide +kernel

theorem ok_root_7_3_6_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.l T3_7.l T4_3.l T5_6.l suffix704 = some suffix704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.l T3_7.l T4_3.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix704
  | decide +kernel

theorem ok_root_7_3_6_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.l T3_7.l T4_3.l T5_6.r suffix704 = some suffix704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.l T3_7.l T4_3.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix704
  | decide +kernel

theorem ok_root_7_3_6_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.l T3_7.l T4_3.r T5_6.l suffix704 = some suffix704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.l T3_7.l T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix704
  | decide +kernel

theorem ok_root_7_3_6_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.l T3_7.l T4_3.r T5_6.r suffix704 = some suffix704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.l T3_7.l T4_3.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix704
  | decide +kernel

theorem ok_root_7_3_6_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.l T3_7.r T4_3.l T5_6.l suffix704 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.l T3_7.r T4_3.l T5_6.l ([0, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_7_3_6_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.l T3_7.r T4_3.l T5_6.r suffix713 = some suffix720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.l T3_7.r T4_3.l T5_6.r ([0, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix720
  | decide +kernel

theorem ok_root_7_3_6_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.l T3_7.r T4_3.r T5_6.l suffix720 = some suffix721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.l T3_7.r T4_3.r T5_6.l ([1079633030391265434] ++ tail) = some tail from by
      intro tail
      rfl) suffix721
  | decide +kernel

theorem ok_root_7_3_6_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.l T3_7.r T4_3.r T5_6.r suffix721 = some suffix722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.l.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.l T3_7.r T4_3.r T5_6.r ([991821686296804582] ++ tail) = some tail from by
      intro tail
      rfl) suffix722
  | decide +kernel

theorem ok_root_7_3_6_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.r T3_7.l T4_3.l T5_6.l suffix722 = some suffix722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.r T3_7.l T4_3.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix722
  | decide +kernel

theorem ok_root_7_3_6_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.r T3_7.l T4_3.l T5_6.r suffix722 = some suffix722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.r T3_7.l T4_3.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix722
  | decide +kernel

theorem ok_root_7_3_6_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.r T3_7.l T4_3.r T5_6.l suffix722 = some suffix722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.r T3_7.l T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix722
  | decide +kernel

theorem ok_root_7_3_6_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.r T3_7.l T4_3.r T5_6.r suffix722 = some suffix722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.l.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.r T3_7.l T4_3.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix722
  | decide +kernel

theorem ok_root_7_3_6_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.r T3_7.r T4_3.l T5_6.l suffix722 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.l.v) T1_5.r T2_7.r T3_7.r T4_3.l T5_6.l ([2191724250698234082] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root_7_3_6_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.r T3_7.r T4_3.l T5_6.r suffix723 = some suffix731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.l.v).add T5_6.r.v) T1_5.r T2_7.r T3_7.r T4_3.l T5_6.r ([0, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix731
  | decide +kernel

theorem ok_root_7_3_6_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.r T3_7.r T4_3.r T5_6.l suffix731 = some suffix731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.l.v) T1_5.r T2_7.r T3_7.r T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix731
  | decide +kernel

theorem ok_root_7_3_6_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.r T3_7.r T4_3.r T5_6.r suffix731 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_7.r.v).add T3_7.r.v).add T4_3.r.v).add T5_6.r.v) T1_5.r T2_7.r T3_7.r T4_3.r T5_6.r ([2046705716718152566] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_7_3_6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_7.v).add T4_3.v).add T5_6.v) T1_5 T2_7 T3_7 T4_3 T5_6 suffix237 = some suffix732 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_7 T3_7 T4_3 T5_6 suffix238 = some suffix732
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix704)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix630)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix256)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix254)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix247)
            · exact ok_root_7_3_6_b0
            · exact ok_root_7_3_6_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix255)
            · exact ok_root_7_3_6_b2
            · exact ok_root_7_3_6_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix603)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix573)
            · exact ok_root_7_3_6_b4
            · exact ok_root_7_3_6_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix619)
            · exact ok_root_7_3_6_b6
            · exact ok_root_7_3_6_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix645)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix644)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix633)
            · exact ok_root_7_3_6_b8
            · exact ok_root_7_3_6_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix644)
            · exact ok_root_7_3_6_b10
            · exact ok_root_7_3_6_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix687)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix654)
            · exact ok_root_7_3_6_b12
            · exact ok_root_7_3_6_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix688)
            · exact ok_root_7_3_6_b14
            · exact ok_root_7_3_6_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix722)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix704)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix704)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix704)
            · exact ok_root_7_3_6_b16
            · exact ok_root_7_3_6_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix704)
            · exact ok_root_7_3_6_b18
            · exact ok_root_7_3_6_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix720)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix713)
            · exact ok_root_7_3_6_b20
            · exact ok_root_7_3_6_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix721)
            · exact ok_root_7_3_6_b22
            · exact ok_root_7_3_6_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix722)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix722)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix722)
            · exact ok_root_7_3_6_b24
            · exact ok_root_7_3_6_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix722)
            · exact ok_root_7_3_6_b26
            · exact ok_root_7_3_6_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix731)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix723)
            · exact ok_root_7_3_6_b28
            · exact ok_root_7_3_6_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix731)
            · exact ok_root_7_3_6_b30
            · exact ok_root_7_3_6_b31


end MUB6Joint.Seed0Native.Slab05_07
