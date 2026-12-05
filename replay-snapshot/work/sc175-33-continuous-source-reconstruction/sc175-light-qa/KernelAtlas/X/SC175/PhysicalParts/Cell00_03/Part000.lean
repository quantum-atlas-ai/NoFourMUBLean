import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell00_03
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_3.v).add v.v) T1_0 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1209833143898623998, 881501036530827262, 7285263568449262, 0, 8793295037483754, 1796157804103584122, 8502955407805210, 1489913029543021138, 2047836016003803194, 2209508205323447702, 1939485741987687710] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix11 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1570181775981137374, 872502066057260646, 88884595623710718, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix17 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([1070475731172121838, 1043559686750440614, 2011613703957277482, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix22 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([21, 7723852427000706, 170287969108360366, 7091183405558090, 21, 8360967666530842, 1768801953656789322, 1125043315159332906, 7865006502140194, 21, 404475150075198458, 7600681874766570] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix34 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([1578557269057100786, 6985102720854738, 21, 7504779247917482, 5, 0, 0, 1352276672257611682, 645484682090763922, 7109024582506458, 7680546741761666, 5, 0, 0, 5, 5, 8439995383437698, 7582797631470090, 7654012567341370, 7337473536448850, 7635737716353794, 7284722957511154, 889935923186936754, 7257557947624258, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix59 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([7021330877578262, 7047907155143066, 1599395380931832802, 0, 6537364679169738, 5, 5, 1283532116687211082, 608555183185393106, 5, 7407601930467434, 7319967475870122, 7213792255765410, 7179642459064818] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix73 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2585073368960440658, 2567059004726414106, 0, 0, 0, 3814555335431355918] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix79 = some suffix282 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 2323864839395989978, 0, 0, 17, 2711174595719057046, 2783231992704061022, 17, 2765217799887752766, 2891318349535268414, 17, 17, 2440958274404339598, 2504202363110911998, 2702421615805059070, 2323864675494457286, 2567199200955805694, 0, 2135550077079932318, 2216060896900591502, 1, 1955511731000692142, 2017964249156095966, 17, 17, 2288320801078365518, 2449966637183684270, 1568742839300001166, 1, 1883695728873499870, 1892223566828154654, 0, 1, 1, 1, 2630110184937901798, 2855289673093451638, 1, 2126366093523128318, 17, 2702166984282221958, 2891317653876944438, 0, 3089476441593007774, 3000150699730972670, 1221301547380504006, 0, 17, 2675146017089515214, 17, 2621102924531363462, 2341914627064168214, 2351634284083547638, 2080943368958205582, 2117631855773592990, 17, 2549045034384497894, 0, 2900325998348750678, 3062455151947411062, 2909333257733041934, 0, 2936355114356296910, 3062455681028656326, 3071463188720520270, 3233592466625735686, 17, 3143520628462603106, 2810254350069247502, 3008412819103485302, 2729189694282460734, 2936354882645806654, 2873305002114452934, 3170542037176667494, 2927347846331878606, 3080469916363001062, 3080470327770401822, 3305649871718779874, 2874280539276774558, 0, 9, 21, 9, 3571362386288053250, 9, 3332672078098352898, 3697463013157415450, 2954368967175040158, 0, 17, 17, 4608147615164106166, 2585918015571398262, 3089889246550093822, 0, 2279533280810700302, 2000824649585839310, 2081445403389455934, 9, 2144886992384077006, 2666350353454845302, 2306695676193057870, 2486241724530683334, 2325048569665137506, 2504774834830625822, 1659017047497673926, 1604736348867579454, 1731109662698949862, 1955999536206638086, 2000714440725237094, 2091142520421346274, 0, 2504141499078463486, 2621709820589780462, 3314656550280499126, 2288118353767682046, 2612447153596346366, 2387566826589916766, 2936547970698350590, 2891318868392046062, 2738196687261609566, 3053448004906815134, 2936355216274541974, 3431750235790028086, 1667610422693613566, 1, 1766971020417855134, 2163479747792064510, 2594494025879654326, 2198379843872673790, 2721121259841523710, 2352043010351410486, 3554259534819188734, 0, 9, 9, 0, 9, 3360281824263376206, 9, 2973148878249822906, 4237894293478443586, 4608244426899092642, 9, 2578425844556398078, 2505736903210596938, 3798715922085025794, 0, 17, 17, 3044573643216407298, 5, 2594617828312194050, 2640190223051610650, 17, 0, 17, 17, 3350685987585477306, 3778527167124785738, 3134512505224605006, 4066755572490554878, 3459158585667934786, 4581044834763323394, 17, 4499225650871137442, 3135813584316003766, 0, 3814556894504482914, 4607241948341769794, 3500653862493091394, 4420115914783806070, 0, 0, 3589376111866498414, 3643419290433358810, 0, 21, 21, 21, 4382008744459200770, 3608346797755281406, 4577517600563026698, 13, 4202065167294770702, 0, 4608326725496374466, 13, 0, 0, 2576884793109826854, 2163173593036106918, 2576717641573112810, 0, 3626834126082705794, 3379751194484283842, 0, 4608837373905331778, 3970424455048324554, 3862601947629461934, 0, 3474966924358158642, 4607495383678534930] ++ tail) = some tail from by
      intro tail
      rfl) suffix282
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_3.v).add T3_8.v).add v.v) T1_0 T2_3 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix282 = some suffix282 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix282
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix282 = some suffix284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 441359844208701274] ++ tail) = some tail from by
      intro tail
      rfl) suffix284
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix284 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 17, 2720181945498791414, 2972383246183591430, 2504009490099834422, 2954369153077370438, 17, 17, 17, 3035433667373812854, 1900596816897634302, 0, 1712431812001066478, 1756940257575587838, 1, 17, 2081234511905443238, 2233794078416375646, 1802099467737239110, 1963727763363631078, 1253649298137648590, 1, 1, 1604595826127777086, 1505028588601561078, 1235459140976512470, 1158563704676192254, 0, 1, 1, 1, 2476987978108850062, 2738240218075037694, 2260964841463312382, 1, 1, 1833929347986636798, 1, 1, 1, 875051098427949054, 0, 1, 17, 0, 17, 17, 17, 17, 2054441268962856054, 2188757738302680878, 1721271851128991054, 1058374214415867902, 17, 17, 17, 17, 0, 17, 17, 17, 17, 2540037647143669734, 2945747440442023934, 1626152660663439358, 2558790094341840894, 17, 17, 0, 17, 1405835194390048766, 17, 0, 17, 1811272776767430654, 17, 0, 3260613348027113118, 2946265971692761086, 3287633786452619222, 3224698145183432702, 0, 2413999111891996214, 17, 1658480365564681574, 2224786114558237958, 1585275354194754958] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_3.v).add T3_8.v).add T4_3.v).add v.v) T1_0 T2_3 T3_8 T4_3 v

theorem ok_root_8_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.l T4_3.l T5_0.l suffix372 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.l T4_3.l T5_0.l ([2819261497113784022] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_8_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.l T4_3.l T5_0.r suffix373 = some suffix406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.l T4_3.l T5_0.r ([0, 2900326403337145598, 3035434169289362678, 2981391307925965982, 3161534984357391454, 2837276111767137622, 3008412674763431246, 2873305045810146574, 3080470311449349334, 17, 17, 3071463128980892594, 3206570877761661850, 2963376721171459182, 3071462940823571590, 2990398430261177366, 3134513386903366658, 2612096258681687726, 2855290235524312750, 2693161214629858910, 3008412648255991302, 2440959670518828902, 2729189626530684774, 2432049348001607414, 2801247297450618606, 2846283173390347558, 3026426849800736062, 2936355302961810590, 3170542063369899118, 2747204119135915430, 2945362202695990726, 2774225888242011470, 3017419856536644902] ++ tail) = some tail from by
      intro tail
      rfl) suffix406
  | decide +kernel

theorem ok_root_8_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.l T4_3.r T5_0.l suffix406 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.l T4_3.r T5_0.l ([2730253453865045086] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.l T4_3.r T5_0.r suffix407 = some suffix600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.l T4_3.r T5_0.r ([0, 9, 3377707817621089146, 9, 9, 2936355663294516414, 3206571195077569582, 9, 3458772979626920746, 3206571271972391682, 3395722113340795538, 21, 3062456212795689882, 3251607054180821826, 9, 3481290806434826762, 2711676766826933414, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 3404729492983917266, 107, 107, 107, 107, 107, 107, 9, 3517811857356917362, 2414474590540746110, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 9, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 3098485103650065370, 0, 21, 21, 107, 107, 107, 107, 21, 21, 107, 107, 3323664982735899138, 21, 107, 107, 107, 107, 107, 107, 3499305179489044730, 21, 21, 21, 3287636125834684946, 3499304948088768994, 107, 107, 9, 3967679368010655938, 2828269357952601302, 0, 107, 107, 107, 107, 107, 107, 107, 107, 3170542518527527586, 3305650267232856714, 107, 107, 3035434607032453970, 3170542364319320898, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 719, 3287635911614270186, 107, 107, 719, 107, 107, 107, 2765957456867224250, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix600
  | decide +kernel

theorem ok_root_8_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.r T4_3.l T5_0.l suffix600 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.r T4_3.l T5_0.l ([2467981232984706926] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_8_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.r T4_3.l T5_0.r suffix601 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.r T4_3.l T5_0.r ([0, 2720182813194546614, 2972384066580372854, 2909333611684678862, 2891319350236982422, 3062455904660122750, 1, 1, 2117070053229121326, 2522085925325479934, 2612096302272507478, 2855290373549833846, 2567060511633346094, 2846283276997197318, 2288030917715906230, 2639117943447052078] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_8_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.r T4_3.r T5_0.l suffix617 = some suffix618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.l T3_8.r T4_3.r T5_0.l ([2397158837181697126] ++ tail) = some tail from by
      intro tail
      rfl) suffix618
  | decide +kernel

theorem ok_root_8_3_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.r T4_3.r T5_0.r suffix618 = some suffix755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.l T3_8.r T4_3.r T5_0.r ([0, 2675270116234276182, 3008413000552156438, 9, 3125506882087472270, 2630427634174487934, 2900326763707796558, 3107492012225842170, 9, 3224585825284852530, 2693161369894137126, 2945362606146211030, 2567456403943885886, 2936355698274454646, 2036321918715399766, 2495082150925324246, 9, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 1622289820403068614, 1991180293025636350, 9, 1766422600539025198, 2495249276358012254, 0, 107, 107, 107, 107, 2621103750509653342, 2792240279095983430, 107, 107, 2909333894817270770, 3044441660685683690, 107, 107, 2792240373275274390, 2927348147733617798, 2783233302559460398, 107, 107, 107, 107, 107, 2279094087247343134, 2504010126173273806, 107, 107, 719, 719, 107, 107, 719, 2747204308600389014, 107, 107, 2423736850723548114, 0, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 107, 2153239587703115230, 2531049375884189430, 2027534621719342310, 0, 107, 107, 107, 107, 2540267680982289470, 107, 107, 107, 2333207651340004574, 2585092571521977678, 9, 2468245271442115718, 107, 107, 107, 107, 1604205053602205222, 1811053977569074934, 9, 107, 107, 107, 107, 107, 1982234743526681966, 2207089269884898838, 1838383437856050366, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix755
  | decide +kernel

theorem ok_root_8_3_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.l T4_3.l T5_0.l suffix755 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.l T4_3.l T5_0.l ([2936354710483233886] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_8_3_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.l T4_3.l T5_0.r suffix756 = some suffix773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.l T4_3.l T5_0.r ([0, 17, 17, 17, 3188556470930516810, 17, 17, 3134513437881649970, 3305649897857493794, 17, 17, 3008412777231158226, 3188556462248274898, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix773
  | decide +kernel

theorem ok_root_8_3_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.l T4_3.r T5_0.l suffix773 = some suffix774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.l T4_3.r T5_0.l ([3143520747594165326] ++ tail) = some tail from by
      intro tail
      rfl) suffix774
  | decide +kernel

theorem ok_root_8_3_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.l T4_3.r T5_0.r suffix774 = some suffix791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.l T4_3.r T5_0.r ([0, 3161535198821075626, 3305650129693502066, 3323665025358784938, 3517319449216641298, 3314657585728465442, 3571362301340584346, 3643429437333039170, 4084772735671789266, 3098484975446674194, 3341678935134685882, 3287645290108766682, 3652427472074754266, 3287635885392259506, 3463275962175367546, 3499305325036136498, 3769520848137119594] ++ tail) = some tail from by
      intro tail
      rfl) suffix791
  | decide +kernel

theorem ok_root_8_3_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.r T4_3.l T5_0.l suffix791 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.r T4_3.l T5_0.l ([2828268551517850726] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_8_3_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.r T4_3.l T5_0.r suffix792 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.r T4_3.l T5_0.r ([0, 3017419942486576050, 3134513361401826234, 2945362443055098926, 3080470269086506046, 2891319170233969878, 3044441343302278414, 2873304934539308158, 3062455827417820294, 2792240107465006462, 2711175511288204622, 2936355209809116502, 17, 17, 17, 3206570843888069474, 17, 2972383980756929514, 3116498980306779150] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_8_3_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.r T4_3.r T5_0.l suffix811 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_0.l T2_3.r T3_8.r T4_3.r T5_0.l ([2900326711313321150] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_8_3_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.r T4_3.r T5_0.r suffix812 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_3.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_0.l T2_3.r T3_8.r T4_3.r T5_0.r ([0, 3044441711638776650, 3188556659707808546, 3116499579955251874, 3305650421382335018, 2909333851741932538, 3071463198345563090, 2891337345424919450, 3098485010363632442, 3143520714772753010, 3242599735170173546, 3368700661840316762, 3044441617518381842, 3152527845777222418, 3071463446724668042, 3206571204145678930, 2882312373763181582, 3125506350656162762, 2891522062900669194, 0, 107, 107, 107, 107, 719, 107, 107, 107, 719, 3413736726858574130, 3368701142118008938, 21, 3107492286793869890, 3242600035499223570, 3161535662329612674, 3332672148004071730, 107, 107, 107, 107, 107, 107, 107, 107, 719, 719, 719, 107, 719, 719, 719, 107, 2630146159474715910, 2900326592726199526, 2522446795974487026, 0, 2783250954745195458, 2963377081822890890, 2711422058790685426, 107, 2594205323591429214, 2792240399112154206, 2495354829876882362, 2747239750016994290, 2954369976789297930, 3089477734084586210, 2963403735748848242, 3134513867478796850, 2810254874646170570, 2945362631941450658, 2747327710725245754, 2945362786225040162, 719, 107, 107, 107, 2315237233278864590, 2558114954214452566, 2207388336381660182, 2450266057296342126, 719, 719, 719, 719, 2621235717457046590, 2819261988319956046, 2540390826167364482, 55, 3116499237032815266, 3278628540711955082, 3224585910983387554, 3449765497923373346, 2945362597296835466, 3116499117410544514, 2954370113754663658, 3170542527218035354] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_8_3_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.l T4_3.l T5_0.l suffix908 = some suffix941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.l T4_3.l T5_0.l ([0, 1784757506487635198, 1820333536643927726, 9, 1901789489788325158, 1505675170158177622, 1460160113231916902, 1595984476828675182, 1586652002520542630, 2108625365188045982, 2252098721940860510, 2135967848548969394, 2270649390067141790, 1865527871182204174, 1954984446547578614, 1901868723345132566, 1982489554458152270, 1388933097150098678, 1253605257542872750, 9, 1424988162189036862, 1051330353943924046, 780920991103971174, 1209088153448262790, 1042349465658781126, 1703903621859241054, 1667549420937924102, 1776181015143549850, 1784985887078878318, 1388783709597650134, 1235336030033735406, 1506070693696736258, 1415805247232273702] ++ tail) = some tail from by
      intro tail
      rfl) suffix941
  | decide +kernel

theorem ok_root_8_3_0_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.l.l T5_0.r.l suffix942 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.l.l T5_0.r.l ([2027138334146179070] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_8_3_0_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.l.l T5_0.r.r suffix943 = some suffix944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.l.l T5_0.r.r ([2369481575450693630] ++ tail) = some tail from by
      intro tail
      rfl) suffix944
  | decide +kernel

theorem ok_root_8_3_0_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.l.r T5_0.r.l suffix944 = some suffix945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.l.r T5_0.r.l ([2811791454058835966] ++ tail) = some tail from by
      intro tail
      rfl) suffix945
  | decide +kernel

theorem ok_root_8_3_0_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.l.r T5_0.r.r suffix945 = some suffix977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.l.r T5_0.r.r ([0, 1, 1, 2261088484139323102, 1, 1, 1, 1, 1, 2531031723220962998, 1, 2666139771836485046, 2999405552390516158, 703, 1, 2378085317679222366, 2684153810402533142, 1, 1, 1, 703, 1, 1, 1, 703, 1, 3554902057266163710, 3793636556407914494, 703, 1, 703, 3347978466356916222] ++ tail) = some tail from by
      intro tail
      rfl) suffix977
  | decide +kernel

theorem ok_root_8_3_0_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.l.l T5_0.r.l suffix977 = some suffix978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.l.l T5_0.r.l ([1721175051909722110] ++ tail) = some tail from by
      intro tail
      rfl) suffix978
  | decide +kernel

theorem ok_root_8_3_0_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.l.l T5_0.r.r suffix978 = some suffix979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.l.l T5_0.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix979
  | decide +kernel

theorem ok_root_8_3_0_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.l.r T5_0.r.l suffix979 = some suffix980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.l.r T5_0.r.l ([1640180850020528126] ++ tail) = some tail from by
      intro tail
      rfl) suffix980
  | decide +kernel

theorem ok_root_8_3_0_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.l.r T5_0.r.r suffix980 = some suffix1006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.r T4_3.l.r T5_0.r.r ([0, 1, 1, 1, 1, 1, 1, 703, 1, 703, 2378014717756727294, 703, 1, 703, 1, 703, 1, 703, 1, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1006
  | decide +kernel

theorem ok_root_8_3_0_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.l.l T5_0.r.l suffix1006 = some suffix1007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.l.l T5_0.r.l ([2873605998950944766] ++ tail) = some tail from by
      intro tail
      rfl) suffix1007
  | decide +kernel

theorem ok_root_8_3_0_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.l.l T5_0.r.r suffix1007 = some suffix1008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.l.l T5_0.r.r ([2864297065520951158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1008
  | decide +kernel

theorem ok_root_8_3_0_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.l.r T5_0.r.l suffix1008 = some suffix1009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.l.r T5_0.r.l ([3756082731611860990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1009
  | decide +kernel

theorem ok_root_8_3_0_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.l.r T5_0.r.r suffix1009 = some suffix1042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.l T4_3.l.r T5_0.r.r ([0, 2846283448301522206, 3080470182910385502, 3017420276810648570, 3332671710319365098, 703, 2864297589766544990, 703, 3035434349635857710, 3134513584203574202, 3359693171047017450, 3314657603423627890, 3607391090272242258, 703, 3143520560706551014, 703, 3332671719110503330, 703, 2927347538023931894, 703, 4356014484673048574, 703, 703, 703, 703, 703, 3458771998019943670, 703, 4607820360197832246, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1042
  | decide +kernel

theorem ok_root_8_3_0_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.l.l T5_0.r.l suffix1042 = some suffix1043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.l.l T5_0.r.l ([2242880348555235326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1043
  | decide +kernel

theorem ok_root_8_3_0_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.l.l T5_0.r.r suffix1043 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.l.l T5_0.r.r ([2594257190345457662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_8_3_0_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.l.r T5_0.r.l suffix1044 = some suffix1077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.l.r T5_0.r.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1077
  | decide +kernel

theorem ok_root_8_3_0_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.l.r T5_0.r.r suffix1077 = some suffix1110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.r T3_8.l.r T4_3.l.r T5_0.r.r ([0, 703, 2648124979476365150, 703, 2765218569561865830, 703, 1, 703, 2513017188030881686, 703, 2945362340310777302, 703, 3071463129684557006, 703, 2765218509859700422, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1110
  | decide +kernel

theorem ok_root_8_3_0_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.l.l T5_0.r.l suffix1110 = some suffix1111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.l.l T5_0.r.l ([1316576045660434430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1111
  | decide +kernel

theorem ok_root_8_3_0_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.l.l T5_0.r.r suffix1111 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.l.l T5_0.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel

theorem ok_root_8_3_0_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.l.r T5_0.r.l suffix1112 = some suffix1113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.l.r T5_0.r.l ([1289748034403946358] ++ tail) = some tail from by
      intro tail
      rfl) suffix1113
  | decide +kernel

theorem ok_root_8_3_0_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.l.r T5_0.r.r suffix1113 = some suffix1114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.l T4_3.l.r T5_0.r.r ([2551285363245273086] ++ tail) = some tail from by
      intro tail
      rfl) suffix1114
  | decide +kernel

theorem ok_root_8_3_0_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.l.l T5_0.r.l suffix1114 = some suffix1115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.l.l T5_0.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1115
  | decide +kernel

theorem ok_root_8_3_0_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.l.l T5_0.r.r suffix1115 = some suffix1116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.l.l T5_0.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1116
  | decide +kernel

theorem ok_root_8_3_0_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.l.r T5_0.r.l suffix1116 = some suffix1117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.l.r T5_0.r.l ([808091753250033662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1117
  | decide +kernel

theorem ok_root_8_3_0_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.l.r T5_0.r.r suffix1117 = some suffix1131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.l.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.l T3_8.l.r T4_3.l.r T5_0.r.r ([0, 703, 1, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1131
  | decide +kernel

theorem ok_root_8_3_0_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.l.l T5_0.r.l suffix1131 = some suffix1163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.l.l T5_0.r.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 331, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 1, 703, 703, 331, 703, 331, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1163
  | decide +kernel

theorem ok_root_8_3_0_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.l.l T5_0.r.r suffix1163 = some suffix1164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.l.l T5_0.r.r ([2541240226003775486] ++ tail) = some tail from by
      intro tail
      rfl) suffix1164
  | decide +kernel

theorem ok_root_8_3_0_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.l.r T5_0.r.l suffix1164 = some suffix1197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.l.r T5_0.r.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1197
  | decide +kernel

theorem ok_root_8_3_0_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.l.r T5_0.r.r suffix1197 = some suffix1229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.l T4_3.l.r T5_0.r.r ([0, 703, 1, 703, 2613768643293687806, 703, 703, 703, 703, 703, 3724904665549144062, 703, 4608110594641856954, 703, 703, 703, 703, 703, 703, 13, 703, 703, 703, 703, 703, 13, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1229
  | decide +kernel

theorem ok_root_8_3_0_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.l.l T5_0.r.l suffix1229 = some suffix1255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.l.l T5_0.r.l ([0, 703, 703, 703, 703, 703, 331, 703, 331, 703, 331, 703, 331, 703, 703, 703, 703, 703, 331, 703, 331, 703, 331, 703, 331, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1255
  | decide +kernel

theorem ok_root_8_3_0_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.l.l T5_0.r.r suffix1255 = some suffix1269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.l.l T5_0.r.r ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1269
  | decide +kernel

theorem ok_root_8_3_0_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.l.r T5_0.r.l suffix1269 = some suffix1302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.l.r T5_0.r.l ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 331, 703, 703, 703, 331, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1302
  | decide +kernel

theorem ok_root_8_3_0_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.l.r T5_0.r.r suffix1302 = some suffix1335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_3.l.r.v).add T3_8.l.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_0.r.r T2_3.l.r T3_8.l.r T4_3.l.r T5_0.r.r ([0, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703, 703] ++ tail) = some tail from by
      intro tail
      rfl) suffix1335
  | decide +kernel

theorem ok_root_8_3_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_0.r T2_3.l T3_8.l T4_3.l T5_0.r suffix941 = some suffix1335 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_3.l T3_8.l T4_3.l T5_0.r suffix942 = some suffix1335
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1110)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1006)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix977)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix943)
            · exact ok_root_8_3_0_b17_b0
            · exact ok_root_8_3_0_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix945)
            · exact ok_root_8_3_0_b17_b2
            · exact ok_root_8_3_0_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix978)
            · exact ok_root_8_3_0_b17_b4
            · exact ok_root_8_3_0_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
            · exact ok_root_8_3_0_b17_b6
            · exact ok_root_8_3_0_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1007)
            · exact ok_root_8_3_0_b17_b8
            · exact ok_root_8_3_0_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1009)
            · exact ok_root_8_3_0_b17_b10
            · exact ok_root_8_3_0_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1043)
            · exact ok_root_8_3_0_b17_b12
            · exact ok_root_8_3_0_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
            · exact ok_root_8_3_0_b17_b14
            · exact ok_root_8_3_0_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1111)
            · exact ok_root_8_3_0_b17_b16
            · exact ok_root_8_3_0_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1113)
            · exact ok_root_8_3_0_b17_b18
            · exact ok_root_8_3_0_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1115)
            · exact ok_root_8_3_0_b17_b20
            · exact ok_root_8_3_0_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1117)
            · exact ok_root_8_3_0_b17_b22
            · exact ok_root_8_3_0_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1229)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1163)
            · exact ok_root_8_3_0_b17_b24
            · exact ok_root_8_3_0_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1197)
            · exact ok_root_8_3_0_b17_b26
            · exact ok_root_8_3_0_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1255)
            · exact ok_root_8_3_0_b17_b28
            · exact ok_root_8_3_0_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
            · exact ok_root_8_3_0_b17_b30
            · exact ok_root_8_3_0_b17_b31

theorem ok_root_8_3_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.l T4_3.r T5_0.l suffix1335 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_3.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_0.r T2_3.l T3_8.l T4_3.r T5_0.l ([0, 9, 9, 9, 9, 2289107742166321970, 9, 9, 2018962262117174226, 9, 9, 9, 9, 1884363991425084194, 1596318496435489610, 1560192933803346898, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_8_3_0_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.r.l T5_0.r.l suffix1353 = some suffix1354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.r.l T5_0.r.l ([2154017216682060974] ++ tail) = some tail from by
      intro tail
      rfl) suffix1354
  | decide +kernel

theorem ok_root_8_3_0_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.r.l T5_0.r.r suffix1354 = some suffix1382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.r.l T5_0.r.r ([0, 9, 4487485670387765246, 107, 107, 107, 107, 2810395696990202918, 4608704791871307350, 107, 107, 107, 107, 107, 107, 9, 1140743060437651454, 3411644492554264574, 107, 107, 3861401840808419046, 3098484365191892966, 9, 3527490982771095650, 703, 3798566860612440062, 107, 107] ++ tail) = some tail from by
      intro tail
      rfl) suffix1382
  | decide +kernel

theorem ok_root_8_3_0_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.r.r T5_0.r.l suffix1382 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.r.r T5_0.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_8_3_0_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.r.r T5_0.r.r suffix1383 = some suffix1384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_3.l.l.v).add T3_8.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_0.r.l T2_3.l.l T3_8.l.l T4_3.r.r T5_0.r.r ([3857650848300235414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1384
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_03
