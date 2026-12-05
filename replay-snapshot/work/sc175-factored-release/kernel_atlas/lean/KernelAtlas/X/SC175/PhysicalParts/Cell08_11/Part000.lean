import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell08_11
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_11.v).add v.v) T1_8 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2047624909552282910, 2155264147669917254, 2245554594545118662, 1587765905185599486, 1192781007261346418, 1895193015407061362, 8696186087025506, 423335047598770842, 279221358238612426, 810646062770510490] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([6442389063125818, 6064664120470442, 346785630994525286, 0, 2506825476694079250, 7777861916559794, 7857129866348938, 0, 890761955625671594, 1043572116340873962, 168643090043137790, 6830077925891374, 502234919263992838] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix23 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2865717985100205454, 1235402464797838146, 0, 0, 185650337188998806, 0, 2837275376746245222, 0, 4644258508033334, 355793147791297942, 1378109455893596858, 0, 1774426351807737022, 4233389169284918690, 2936354173118675778, 0, 0, 0, 0, 3290882289725039094, 3227691801866280966, 3227946957345939462, 0, 1957441959819746282, 7154498759175254, 6504013211372830, 2018927603326393998, 960735145693745150, 0, 501724745382166422, 1244959258563321198] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix54 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2981690314539053054, 0, 0, 0, 1103390693878771070, 0, 2359894380155038982, 17, 0, 17, 0, 0, 0, 2885296334140260358, 6389204466158982, 5576128636063678, 0, 1078026274507522046, 1406692651377475582] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix73 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 3386714292473604074, 2812131922818670598, 0, 2911052990551605254, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix80 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([4283239233497317382, 3491577190676619270, 3180289002995671134, 2927347950619641266, 3244169923943333894, 3459063578427679086, 0, 806152964500592694, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix89 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 2612095277185681602, 0, 3508312140996883446, 3161534832133088682, 3260614479545893286, 2738196785155933202, 17, 3278628344875934702, 2909333059366880666, 0, 3949849940569846382, 3616451394820977786, 3616865128954032134, 3188785592599982654, 3590230267291717910, 3697463144714757138, 3413736106147210682, 3715477818261750166, 3986239162269319174, 3260613980918907894, 3895692000695906678, 0, 3297664067201426610, 2999405869883730258, 17, 0, 2314858316961400338, 0, 2702264685290329258, 3144338165759374346, 9, 2891318532226311674, 3463328152792802458, 0, 3635214136354571378, 3188556873681496178, 17, 1594570479096515590, 2338728375500601626, 2338724402655492342, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_7.v).add v.v) T1_8 T2_11 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix132 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([2801678769290710334] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix133 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix135 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([2837276034374192278, 0, 0, 3724599504557610106, 3260631839886546450, 3188812126907609806, 2197764821239612954, 2504168157804803306, 2171675961479665490, 3580369476984538530, 3224584938918733522, 3377707768622621818, 2062688209893583282, 3778801552458782410, 1806783475039968362, 0, 5, 3342681408580621946, 3572295334056956502, 1722059083999090334, 0, 3698263190301168078, 5, 2694968015866304386, 4165837824039384250, 3733491864691922530, 3716585288210847506, 3424040616953124986, 4084773400114254422, 4121839792168112798, 0, 3616442044678185638, 3904944979454161518, 3463275548016755614, 3760776834431624054, 3832790817371288406, 5, 3616573882993841234, 4031247881590895738, 3251668354810397038, 3580677289363718422, 3044441079024419462, 3395967981666607670, 3350853314476655078, 3842070983272411574, 3053571595396481830, 3544789199767761678, 17, 3922686596000989878, 17, 3787534446317831102, 3832570760318198726, 4310172111584359310, 3616397797782365386, 4093972683493635242, 3251606580103029342, 3643454906479173998, 3062455258255868790, 3458771956971192990, 3395721970041938606, 3976800628424700398, 3125505799101154278, 2994902126200797926, 0, 4103401983544300422, 5, 3950288942062850262, 3779099156326433302, 4184801019781861934, 4355929670902878694, 4130679020192961342, 5, 4238272623882900126, 4103129192991757246, 4607963540060394514, 4562804080799462666, 3995052139194016038, 4364725274349965590, 3823862344867668582, 4211576189502771830, 4535695312379179502, 4572493268901696358, 3613033231139477790, 4581376953688265810, 3572871073009506050, 5, 0, 3580889297303114558, 5, 3143828915781522554, 3491638763984000530, 5, 4174844297713169930, 4121847338408875818, 3877607851505800118, 4040836176079230274, 2000125997886283094, 0, 4247446476458382530, 879, 879, 879, 879, 587, 3870002121017399138, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 879, 2857440691506649922, 3182200481795545858, 0, 5, 3978546020173747850, 3906408995161642874, 5, 0, 3753383571394401650] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix261 = some suffix456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([3054851895091522298, 2819262022361484106, 0, 0, 1855596983365875434, 1234733768233982170, 2404929939848177554, 1963577709024975266, 0, 3108300580968208314, 0, 9, 5, 2675339449413034822, 3062903876430955286, 9, 2522445880759673890, 3054160637275690026, 2711878037574481258, 0, 9, 9, 3689572384106534002, 3360809267711366610, 1739136050326632554, 2361392685992196266, 2082302553667672250, 0, 1172373085068761674, 2145967596934011466, 3368699921229805546, 0, 3287635016461780130, 3616617476912178298, 3413876543591511378, 3815057258183128466, 2828268155118076854, 3188749441860895590, 2981539698148222082, 2756298655229453410, 1531829704208698498, 2459052107636467082, 2936767550304953786, 3625404662122153170, 3886789250750666186, 17, 3251606176485032926, 3062454794525132034, 2882311221629617418, 0, 987, 987, 987, 987, 987, 987, 879, 879, 987, 987, 879, 587, 987, 987, 987, 879, 987, 987, 879, 987, 879, 879, 987, 987, 879, 879, 987, 987, 2648123860609451546, 3125566693365392906, 0, 3968276136249275554, 5, 3589912529906852702, 4022662276326372238, 3405238290617754770, 9, 3851446686425928890, 4212380610829751730, 3554217537745548842, 4203302519096481506, 3977010536361526498, 4355646933256386122, 3661697307622368174, 4067451835966821342, 3490542654718461162, 3914337866772260146, 0, 987, 4364794638071845970, 987, 4337764149725344954, 4454857860295775466, 5, 987, 587, 587, 987, 987, 587, 587, 587, 587, 879, 4319661884775019610, 987, 4292631396428510402, 879, 4608243812438341034, 987, 4608217303933761026, 879, 879, 987, 987, 879, 879, 879, 987, 4590291287378253218, 3689008643879859834, 4338128766678366010, 1382769612383875070, 2081543586332032562, 0, 2576410186328045114, 3234792650410301258, 2874297714730866882, 4076643933134788634, 1621585413456834558, 0, 5, 987, 587, 987, 987, 3770922740287019082, 5, 3906707211795044858, 4607892252319380970, 879, 879, 987, 987, 1905668483107360766, 879, 4077738272728554082, 2422944059696056402, 3270015995535882666, 2912098561313217686, 0, 5, 3379645644779034986, 5, 0, 5, 587, 587, 587, 587, 587, 587, 5, 5, 879, 587, 987, 987, 879, 879, 4141219375162071722, 5, 3888930324951865658, 3717124967905630778, 3888973764410481274, 5, 3101653446919462262, 0, 0, 0, 3235882455260993346, 3037924917866813858, 3726413676865918898, 3379872363990071954, 3191180520759237098] ++ tail) = some tail from by
      intro tail
      rfl) suffix456
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix456 = some suffix459 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([2597020084334848546, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix459
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix459 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([0, 0, 1578557269057100786] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix462 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([0, 0, 2506651604812307322, 5, 2398495342799625186, 5, 0, 2641821672386075538] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix470 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([0, 1965490694399204678, 0, 2524341478981901454] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix474 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([1837476900799056934, 2053808278312124414] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix132 = some suffix476 := by
  have h12 : allH [] run_root_7 suffix476 = some suffix476 := rfl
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

theorem ok_root_8 : run_root T3_8 suffix476 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([2604144907645504622, 2776068230787403078, 2866359893732788866, 2857458054320589730, 2902581979062999826, 3636722099361421906, 0, 0, 0, 2641408844072229934, 0, 2785945716525112162, 3501623137773452098, 3271271381005769602, 2370146844618841074, 0, 0, 2317580082861841526, 5, 0, 0, 0, 0, 2480166748188318830, 2137875996320210270, 1876588053741444126, 0, 2570230090487045198, 2399120010355154214, 2570248008549539094, 2210413053558988358, 2345371500208856606, 5, 0, 0, 1579227971980369670, 0, 2182850938832690814, 2561179635404512862, 2084035234307562894, 2291051210570874198, 1750540328135302326, 0, 1424113845556153630, 1500639854580899354, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_9.v).add v.v) T1_8 T2_11 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix522 = some suffix524 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([2812712286166928130, 1235402464797838146] ++ tail) = some tail from by
      intro tail
      rfl) suffix524
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix524 = some suffix525 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix525
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix525 = some suffix525 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix525
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix525 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([2904660457866764270] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix526 = some suffix536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([0, 0, 3627459360077553670, 4175944800564539398, 3699305907811426310, 4418356568606593030, 0, 4084773528761725814, 3544340937248540106, 1549246748982738182] ++ tail) = some tail from by
      intro tail
      rfl) suffix536
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix536 = some suffix769 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 0, 3816452377641227818, 3600525748433065866, 0, 4122891043853046962, 1, 4510297850034335838, 4556037378476871686, 4330259125804995246, 4573823233295503454, 4194931148624762050, 4528250675716608206, 4610115801033584702, 4465349651070980774, 4591855223714345150, 0, 4059435960474015018, 3933458195825038858, 5, 4185493010227663742, 3950900960485709218, 4014531905545311490, 3834035896609412746, 3960444583497700866, 4483144310941823230, 4149437782005126086, 4267068002215662350, 3996464739109573906, 4104384073051411786, 3987439895919466018, 3861075077793584914, 4284422762853831582, 4031767927567947226, 4104507235441317154, 3896928038985668290, 4194834357325665506, 4014417487499105818, 4501088340531073382, 4248367534622905334, 4393124931366294294, 4086431264331011378, 0, 5, 4574148379180798462, 4150220401634448514, 5, 4456782187462660726, 4276338894804358282, 4150378584894084594, 4609983876696142438, 0, 5, 5, 3888589239352301090, 3735150072682256194, 5, 5, 5, 5, 4096018945243354274, 3879502926850299410, 3970014715031066066, 5, 3888492542315992786, 5, 3978599745005295178, 3798077390815500154, 3879705082043832114, 3717214770089170954, 4077837420840621514, 3915452567487780538, 5, 4222119846252385450, 3960497437172307514, 4096141995695674858, 3861576420299904778, 0, 4221988034108724014, 4519674484466364710, 4357052162514096950, 0, 4375576708321907358, 4059937414674650266, 5, 4564807220339937926, 4186029528172205218, 4384733354759558202, 4060042907300664778, 0, 4537196302152528182, 4609438579456750262, 4600888810967265582, 0, 4032405617837610562, 3905996802117080890, 4401358135059551182, 4121593715384915490, 4212488167728616778, 3977816996258518786, 4068390400082056762, 4510033966950207966, 4365294093547344946, 4528206660505703222, 4194412196618311018, 4500230721671025674, 4229363558762157698, 4320442737515042178, 4067673578965833562, 4482189883326076026, 4564200307277534102, 4302357961705002418, 4610018468010587418, 0, 3816100653986486194, 4077626254562432634, 3860995921428879290, 3978757962658223986, 3780177263954237530, 3978450271477962458, 4357236759721940170, 4059506345961854578, 4240310080253203994, 3960620513419597642, 4185633583660013242, 3950909670100572186, 3861127776614488258, 4510368088834708730, 4176520882895722170, 4077679013579986850, 4411157084767932846, 4483821548066575850, 0, 3663136347557730138, 3465276936400410658, 0, 3725694290198796178, 3843069475561674346, 3887300707044300634, 3779522050192840666, 4040836647917458898, 3905952821853296290, 3806649175278360458, 0, 5, 3744148501638944530, 5, 3689691838375008330, 5, 3816170928350435162, 5, 3807067023695943498, 3716775008790386682, 3717162045120976850, 5, 3253211947318909106, 3546535380859754466, 0, 4086448856525444378, 0, 3861497350237197810, 5, 3951490263712536082, 3807128604937033482, 3843544481177540314, 3708198860699473818, 13, 4015042172700071314, 3798587701255476898, 0, 3618135638282344610, 0, 3968031334743414714, 3842317427006249010, 17, 4130662435726038570, 3995848969790953194, 3878451751346509802, 3923056859371542698, 4247448274434266778, 4085696756388468554, 3977196786111486050, 3404729383058446626, 0, 3743537181923219618, 3689194833592719674, 3671730164707891458, 3870117444097939338, 3878983957471041426, 3779618755500316754, 3789114154653063202, 3689753385105365170, 3815339766556137746, 3734582707477289338, 3977887313203042290, 3860410947201931466, 3879063079056578698, 3770602734189812018, 3473066152085690834, 3780608469401344162, 0, 4203428209145943378, 13, 4338395580536460706, 4139792745587808026, 0, 0, 4068504792081634890, 3897042353608726354, 3951586986032109338, 3789140577291868138, 4348220901779575930, 13, 4204255075318633906, 3933669421788174042, 4203524931390019226, 4013951320321955770, 4095667101103036282, 3906102311922964570, 4519393008965186754, 4248666600862914130, 4447546409205372418, 4122794363476514634, 0, 3788735905884280834, 3689841354608744554, 3744245369962239914, 3896536509766965386, 3788683120534886642, 3897227139795130426, 0, 2865630121052609210, 1749766315603664046] ++ tail) = some tail from by
      intro tail
      rfl) suffix769
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix769 = some suffix805 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 3835548089179969418, 0, 5, 5, 5, 5, 5, 3583206223404603322, 3754052458909800842, 3934759903696189802, 0, 3289891392825858242, 0, 5, 5, 5, 3898062785459787402, 5, 2983787553087297810, 0, 3717258750352955554, 5, 3807251637999769882, 0, 3861690786353518546, 3699253199484491882, 4078312460635870922, 3816751624336971690, 4014830859981953098, 3816258897358887154, 9, 4014945320680036402, 0, 3789386910309292258, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix805
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix805 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix806 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix806 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([2300190853731270214, 2174045800391253910] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix808 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([0, 1984463650274729734] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix810 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([0, 686521862022311450] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix522 = some suffix812 := by
  have h12 : allH [] run_root_9 suffix812 = some suffix812 := rfl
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

noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add v.v) T1_8 T2_11 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_10_1 : run_root_10 T4_1 suffix812 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix812 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([0, 9, 2740548872726517218, 2406183307449463758] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix816 = some suffix822 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([0, 2769225591971950078, 3011283777159647238, 2812333712664064006, 2793101399631826950, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix822
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix822 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([0, 0, 0, 0, 1, 1, 1, 0, 3726108213537320966, 3914986830647185414, 3976757635138884302, 2839065491243393030, 2648124861571768670, 1, 3941859135406739462, 1, 1, 2289766700740624390, 1, 0, 3636607519630622726, 1, 1, 0, 4130821083413557254, 3823564543847298106, 3009894413827825670, 2729189207751820198, 3726539015207682054, 4067665255747907766, 1, 2775478861304176646, 4355534992127836190, 17, 3189620575956295686, 2756210465911792970, 3888492765706133510, 4184380613975814526, 3028647550227234822, 3027104382260305926, 2375351911747416242, 0, 1929513382331174918, 1130744565527647110, 2064242967416877062, 1468180071095907594, 1, 1415452234350588062, 0, 956636081036456054, 0, 2747204156184429230, 0, 2359893544167966714, 17, 2476987409181664778, 1603288849745892674, 2378094047507857414, 492026109467029910, 5558047168801794, 1191574409110887926, 2092548690911698294] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

noncomputable def run_root_10_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_11.v).add T3_10.v).add T4_5.v).add v.v) T1_8 T2_11 T3_10 T4_5 v

theorem ok_root_10_5_0 : run_root_10_5 T5_0 suffix884 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_10_5_1 : run_root_10_5 T5_1 suffix884 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_10_5_2 : run_root_10_5 T5_2 suffix884 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_10_5_3 : run_root_10_5 T5_3 suffix884 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_10_5_4 : run_root_10_5 T5_4 suffix884 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_10_5_5 : run_root_10_5 T5_5 suffix884 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_5 T5_5 ([0, 3290418866276057094] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_10_5_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.l T4_5.l T5_6.l suffix887 = some suffix981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.l.v) T1_8.l T2_11.l T3_10.l T4_5.l T5_6.l ([0, 3699974676874903558, 3736645313244725254, 4132549162623881222, 1, 1, 0, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 3772498463331295238, 1, 1, 3817015533418758150, 3835786086019629062, 0, 4592215863205286062, 887, 4610212652290019694, 887, 1, 887, 4223443554347618310, 887, 1, 887, 4610502923125125198, 4600976771939111406, 1, 887, 3989335375302803462, 887, 4574192668535705846, 4492503318718845686, 4610221465470669198, 4420454426251105190, 4070224332768477190, 4592136698489802814, 4277521985653551110, 779, 1, 4555949571741798798, 4610511736297377910, 4573955174099440158, 1, 4250197051763929094, 4043422594111823878, 4466471143356329990, 3002206262673956870, 3128988422444949510, 0, 887, 887, 3390646153146949638, 779, 887, 1, 887, 887, 1, 887, 887, 887, 1, 779, 779, 779, 1, 887, 2643487466252607494, 779, 1, 887, 1, 887, 887, 1, 887, 1, 3880646461113958406, 1, 3065793218561064966] ++ tail) = some tail from by
      intro tail
      rfl) suffix981
  | decide +kernel

theorem ok_root_10_5_6_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.l suffix982 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.l ([4176521304926826510] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_10_5_6_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.r suffix983 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.r ([3914463523639399382] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_10_5_6_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.l suffix984 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.l ([0, 887, 415, 415, 415, 887, 887, 415, 415, 887, 887, 415, 415, 887, 887, 415, 415, 887, 887, 415, 415, 887, 887, 415, 415, 887, 887, 415, 415, 887, 887, 887, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_10_5_6_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.r suffix1017 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.r ([0, 415, 415, 415, 415, 415, 415, 415, 415, 415, 887, 415, 415, 415, 887, 415, 415, 887, 887, 415, 415, 887, 887, 415, 415, 887, 887, 415, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_10_5_6_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.l suffix1046 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.l ([2875481376450904070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_10_5_6_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.r suffix1047 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.r ([2729770385998446934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_10_5_6_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.l suffix1048 = some suffix1079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.l ([0, 887, 887, 887, 415, 887, 887, 887, 887, 887, 887, 887, 415, 887, 887, 887, 887, 887, 415, 887, 887, 887, 887, 887, 887, 887, 415, 887, 887, 887, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1079
  | decide +kernel

theorem ok_root_10_5_6_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.r suffix1079 = some suffix1100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.r ([0, 887, 415, 887, 415, 415, 887, 887, 887, 415, 415, 887, 887, 887, 887, 415, 415, 887, 887, 887, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix1100
  | decide +kernel

theorem ok_root_10_5_6_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.l suffix1100 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.l ([3726864565222191110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_10_5_6_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.r suffix1101 = some suffix1102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.r ([3987308547926135006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1102
  | decide +kernel

theorem ok_root_10_5_6_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.l suffix1102 = some suffix1103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.l ([4159368776741392390] ++ tail) = some tail from by
      intro tail
      rfl) suffix1103
  | decide +kernel

theorem ok_root_10_5_6_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.r suffix1103 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.r ([3987501855553884902] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_10_5_6_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.l suffix1104 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

theorem ok_root_10_5_6_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.r suffix1105 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.r ([2614149770689298438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_10_5_6_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.l suffix1106 = some suffix1122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.l ([0, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1122
  | decide +kernel

theorem ok_root_10_5_6_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.r suffix1122 = some suffix1141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.l.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.l T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.r ([0, 415, 415, 887, 887, 887, 887, 415, 415, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1141
  | decide +kernel

theorem ok_root_10_5_6_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.l suffix1141 = some suffix1142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.l ([4284396589617090686] ++ tail) = some tail from by
      intro tail
      rfl) suffix1142
  | decide +kernel

theorem ok_root_10_5_6_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.r suffix1142 = some suffix1143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.l.l T5_6.r.r ([4085178208708727858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1143
  | decide +kernel

theorem ok_root_10_5_6_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.l suffix1143 = some suffix1176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.l ([0, 887, 887, 887, 415, 887, 887, 779, 415, 887, 887, 887, 415, 887, 887, 887, 415, 4212725722143266074, 887, 779, 887, 779, 887, 779, 779, 4456316140603315046, 887, 4384267265315443710, 887, 887, 887, 887, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1176
  | decide +kernel

theorem ok_root_10_5_6_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.r suffix1176 = some suffix1209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.l T4_5.l.r T5_6.r.r ([0, 887, 887, 415, 415, 887, 887, 415, 415, 887, 887, 415, 415, 887, 887, 415, 415, 887, 3770286152444025082, 887, 3743370090540701954, 887, 887, 779, 887, 887, 3914718094123079634, 887, 887, 887, 887, 887, 415] ++ tail) = some tail from by
      intro tail
      rfl) suffix1209
  | decide +kernel

theorem ok_root_10_5_6_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.l suffix1209 = some suffix1239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.l ([0, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 1367, 887, 887, 887, 1367, 887, 887, 887, 1367, 887, 887, 887, 887, 887, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1239
  | decide +kernel

theorem ok_root_10_5_6_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.r suffix1239 = some suffix1265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.l.l T5_6.r.r ([0, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 2720181531486190210, 887, 887, 887, 887, 887, 887, 3134513225501694050, 887, 887, 887, 887, 887, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1265
  | decide +kernel

theorem ok_root_10_5_6_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.l suffix1265 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.l ([0, 887, 887, 779, 779, 887, 887, 779, 779, 887, 887, 887, 887, 887, 887, 887, 887, 779, 779, 779, 779, 779, 779, 779, 779, 887, 887, 779, 779, 887, 887, 779, 779] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_10_5_6_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.r suffix1298 = some suffix1331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.l.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.l T3_10.l.r T4_5.l.r T5_6.r.r ([0, 887, 887, 415, 415, 887, 887, 887, 887, 887, 887, 415, 415, 887, 887, 887, 887, 887, 887, 779, 887, 887, 887, 779, 779, 887, 887, 887, 887, 887, 887, 779, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1331
  | decide +kernel

theorem ok_root_10_5_6_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.l suffix1331 = some suffix1332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.l ([3870909453097226246] ++ tail) = some tail from by
      intro tail
      rfl) suffix1332
  | decide +kernel

theorem ok_root_10_5_6_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.r suffix1332 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.l.l T5_6.r.r ([4086185429454664030] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_10_5_6_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.l suffix1333 = some suffix1366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.l ([0, 887, 887, 887, 887, 887, 887, 887, 887, 1, 1027, 4601135101471109398, 1027, 887, 887, 887, 887, 4573805640673292774, 4456219332124349350, 4582804043784598118, 4384170474016347178, 887, 887, 887, 887, 4592163086538248374, 4609737680736080398, 4592145494310187334, 4600712889253278342, 1, 887, 4259340624577040390, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1366
  | decide +kernel

theorem ok_root_10_5_6_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.r suffix1366 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.l.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.l T4_5.l.r T5_6.r.r ([0, 887, 887, 415, 415, 887, 887, 415, 415, 1027, 1027, 887, 1027, 887, 887, 887, 887, 4230616898150077778, 4077160070608066202, 887, 1027, 887, 887, 887, 887, 4465164924418528182, 1027, 1027, 1027, 887, 887, 887, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_10_5_6_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.l suffix1399 = some suffix1410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.l ([0, 887, 887, 887, 1, 887, 887, 1, 887, 887, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1410
  | decide +kernel

theorem ok_root_10_5_6_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.r suffix1410 = some suffix1428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.l.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.l.l T5_6.r.r ([0, 887, 887, 887, 887, 887, 887, 3879565100839743494, 3824004683362808750, 887, 887, 887, 887, 887, 887, 887, 887, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1428
  | decide +kernel

theorem ok_root_10_5_6_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.l suffix1428 = some suffix1458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.l.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.l ([0, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1458
  | decide +kernel

theorem ok_root_10_5_6_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.r suffix1458 = some suffix1491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.l.r.v).add T2_11.l.r.v).add T3_10.l.r.v).add T4_5.l.r.v).add T5_6.r.r.v) T1_8.l.r T2_11.l.r T3_10.l.r T4_5.l.r T5_6.r.r ([0, 887, 887, 415, 415, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887, 887] ++ tail) = some tail from by
      intro tail
      rfl) suffix1491
  | decide +kernel

theorem ok_root_10_5_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_11.l.v).add T3_10.l.v).add T4_5.l.v).add T5_6.r.v) T1_8.l T2_11.l T3_10.l T4_5.l T5_6.r suffix981 = some suffix1491 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.l T2_11.l T3_10.l T4_5.l T5_6.r suffix982 = some suffix1491
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
            · exact ok_root_10_5_6_b1_b0
            · exact ok_root_10_5_6_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
            · exact ok_root_10_5_6_b1_b2
            · exact ok_root_10_5_6_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
            · exact ok_root_10_5_6_b1_b4
            · exact ok_root_10_5_6_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1079)
            · exact ok_root_10_5_6_b1_b6
            · exact ok_root_10_5_6_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
            · exact ok_root_10_5_6_b1_b8
            · exact ok_root_10_5_6_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
            · exact ok_root_10_5_6_b1_b10
            · exact ok_root_10_5_6_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
            · exact ok_root_10_5_6_b1_b12
            · exact ok_root_10_5_6_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1122)
            · exact ok_root_10_5_6_b1_b14
            · exact ok_root_10_5_6_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1142)
            · exact ok_root_10_5_6_b1_b16
            · exact ok_root_10_5_6_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1176)
            · exact ok_root_10_5_6_b1_b18
            · exact ok_root_10_5_6_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1239)
            · exact ok_root_10_5_6_b1_b20
            · exact ok_root_10_5_6_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
            · exact ok_root_10_5_6_b1_b22
            · exact ok_root_10_5_6_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1332)
            · exact ok_root_10_5_6_b1_b24
            · exact ok_root_10_5_6_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1366)
            · exact ok_root_10_5_6_b1_b26
            · exact ok_root_10_5_6_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1410)
            · exact ok_root_10_5_6_b1_b28
            · exact ok_root_10_5_6_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1458)
            · exact ok_root_10_5_6_b1_b30
            · exact ok_root_10_5_6_b1_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_11
