import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_11.v).add T2_4.v).add v.v) T1_11 T2_4 v L4 L5

private noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_4.v).add T3_0.v).add v.v) T1_11 T2_4 T3_0 v L5

private def feed_root_0_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_0 (tail : List ℕ) : run_root_0 T4_0 (feed_root_0_0 tail) = some tail := by rfl

private def feed_root_0_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_1 (tail : List ℕ) : run_root_0 T4_1 (feed_root_0_1 tail) = some tail := by rfl

private def feed_root_0_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_2 (tail : List ℕ) : run_root_0 T4_2 (feed_root_0_2 tail) = some tail := by rfl

private def feed_root_0_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_3 (tail : List ℕ) : run_root_0 T4_3 (feed_root_0_3 tail) = some tail := by rfl

private def feed_root_0_4 (tail : List ℕ) := [0, 13, 13, 0, 0, 13, 13, 13, 13, 0, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 21, 13, 13, 21, 4186720381926926602, 13, 4087614801921378434, 21, 2795503921507682634, 0, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 3925423642358212770, 3970512415609194450, 4610155512022918722, 3727309239345084378, 13, 4547175477503300794, 0] ++ tail
private theorem ok_root_0_4 (tail : List ℕ) : run_root_0 T4_4 (feed_root_0_4 tail) = some tail := by rfl

private noncomputable def run_root_0_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_0.v).add T4_5.v).add v.v) T1_11 T2_4 T3_0 T4_5 v

private def feed_root_0_5_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_5_0 (tail : List ℕ) : run_root_0_5 T5_0 (feed_root_0_5_0 tail) = some tail := by rfl

private def feed_root_0_5_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_5_1 (tail : List ℕ) : run_root_0_5 T5_1 (feed_root_0_5_1 tail) = some tail := by rfl

private def feed_root_0_5_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_5_2 (tail : List ℕ) : run_root_0_5 T5_2 (feed_root_0_5_2 tail) = some tail := by rfl

private def feed_root_0_5_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_5_3 (tail : List ℕ) : run_root_0_5 T5_3 (feed_root_0_5_3 tail) = some tail := by rfl

private def feed_root_0_5_4 (tail : List ℕ) := [0, 4014633619499608402, 4608181169854323090, 13, 3490295426938694626, 2303309995582476286, 4609372885298641170, 13, 4608286464773422094, 13, 4159162224223922146, 13, 4347249081184037298] ++ tail
private theorem ok_root_0_5_4 (tail : List ℕ) : run_root_0_5 T5_4 (feed_root_0_5_4 tail) = some tail := by rfl

private def feed_root_0_5_5 (tail : List ℕ) := [0, 0, 13, 13, 13, 4608466664380598058, 13, 13, 13, 13, 13, 3663643119835523498, 4375106307500107754, 13, 13, 13, 13, 13, 13, 13, 4464712107360962314, 13, 13, 13, 0, 13, 4608643204213228898, 13, 13, 4276167852641552362, 21, 21, 21, 13, 4402136700820989922, 21, 13, 4608862986204210498, 21, 13, 13, 0, 4608304993376486570, 3842111450312935946, 4607926340365264514, 4607751685633049462, 4356995153102837930, 4609127075546564082, 4609084001436582902, 3807318503591406154, 4608871550594869162, 4572385727635224722, 4608670387337012586, 4608581863993099490, 4004786394086918498, 4608277994889471690, 4608041595652949146, 0, 4608556115278586614, 4608313913298560146, 21, 4608200586366755286, 21, 21, 4609004015473223138, 21, 4608837847592256446, 21, 4608723052000330574, 4608485209428845858, 21, 4608288203649221406, 0, 13, 13, 13, 13, 13, 13, 0, 13, 13, 21, 13, 0, 3440860074667715586, 4607363158316271690, 3188554595972237602, 0, 4039735663253369390, 17, 3859591420267713518, 2936353969920549962, 3985692948668911934, 3332669878378792386, 4607268149026316814, 3472282669644112382, 4373451289123094534, 3143518384447948730, 4400023091866178578, 3242598607192835234, 4535132042893852910, 4102785946266718942, 17, 17, 9, 4057750362200748590, 17, 4075763021172795770, 2747202149730724370, 0, 17, 17, 17, 3805548722854728446, 17, 17, 17, 17, 17, 4165835764996068778, 3071461546135397994, 4255908590867510022, 17, 17, 17, 4048742870343160970, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3527752278836333474, 4608484273167690050, 4436252693329886098, 0, 4264914112521201362, 4608094689292682166, 4346139232873636190, 4608174824951447798, 3814553848499530106, 4607830479875147066, 3940656257511113986, 4607786255359211378, 3634410838446228994, 4607364725543477990, 4607462358831964254, 3449762961368737746, 4544138090887984258, 3562353939958023418, 4607198183807672790, 4608730830751205674, 21, 4608820814878520346, 21, 4203072320238906202, 21, 4608235195757147866, 21, 4607372083882837786, 21, 4607497020269666958, 21, 4327963784882424210, 21, 4418037405360203082, 21, 3450553368276331830, 4607899452905654946, 2792237171847085530, 0, 3517316255448009442, 4607548807103788674, 4607663363283916602, 2731, 17, 4607258475644778378, 2735, 4607421569593952086, 17, 17, 17, 4382009174208344990, 17, 17, 17, 17, 3914573662873103486, 4608379814161336242, 4607601395612977482, 21, 3851136239678647678, 4608111503008024714, 2735, 2731, 3976683030725073650, 4607715735277483754, 4039734787113027434, 4607707858432951418, 17, 4607469380038907858, 17, 4607461473121219962, 13, 13, 4138813477128906986, 4607522565850867226, 17, 17, 17, 4382008530231052130, 0, 4607970758053537274, 4608353778505942090, 4607716886881764102, 4608165753469469030, 4607478352594339610, 4589174997300085778, 4607752585819890286, 4111793385611453666, 4608739969222428474, 21, 4608450844975785202, 21, 4608344299303217234, 4608652544416941778, 0, 4608121059494855906, 21, 21, 21, 4607945103081919906, 21, 4607963322442007502, 21, 4607610929351504986, 21, 4607637944796230270, 21, 17, 21, 4607479537628042078, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608216722248910506, 21, 4607883557390926970, 21, 13, 4607452686020363674, 4607778433176151082, 4284832004830234578, 4356942375443162890, 4608216989081429618, 4608234680118920538, 4607302586098386914, 4508109345743071074, 0, 13, 13, 3781176514504411578, 4366591689143986250, 13, 13, 13, 13, 13, 13, 13, 4258320580293322634, 13, 13, 13, 13, 13, 13, 4024669961284880834, 4520030735563098250, 13, 13, 13, 13, 13, 13, 4285781982414833618, 13, 13, 13, 13, 0, 21, 21, 21, 21, 13, 21, 21, 4258390948501112698, 21, 4609601565632898530, 21, 13, 4312284610523637674, 21, 21, 21, 21, 21, 21, 21, 21, 4276801170894456746, 21, 21, 21, 13, 21, 21, 21, 0, 4483799629548591402, 4609698692416505570, 4609593942592918890, 3997103006172703298, 4609504757262305346, 4609434801810733370, 4609321022990091946, 4249286993626773530, 4609443537175963074, 3906705558293006706, 4609179241884272498, 4608871757477935082, 4608933952107324850, 21, 4321722818787957282, 21, 21, 4375968324891900018, 4609971216538904194, 4051339715487844706, 4609733326706190290, 4609636982661437522, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 13, 13, 13, 13, 13, 13, 13, 4000745028161449146, 0, 3753627151083572018, 4528184713828731266, 4608880312800705370, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 5, 21, 21, 5, 21, 21, 21, 21, 21, 21, 21, 21, 21, 13, 4590839284090710698, 4608040311347690862, 0, 3996742365243862230, 21, 21, 21, 3951345728888253846, 21, 4608599368677329926, 21, 4022937130667297714, 21, 21, 21, 3950584867286994046, 21, 4607539431432776282, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 13, 13, 4608251383644498362, 4608520419561785106, 13, 13, 4607486174835821394, 4608049922823039026, 4078273351994698442, 4609671736480917890, 4609549055696525970, 21, 4609407870560045666, 4609109250701900762, 4609127417852193082, 13, 13, 4609223308390500770, 21, 13, 13, 4608713117555722962, 4608854464384583826, 0, 21, 21, 21, 21, 4609038872589215994, 21, 21, 21, 4609029913899788138, 21, 21, 21, 13, 21, 4608305357018957490, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 13, 13, 13, 4141095048754423474, 13, 13, 13, 13, 13, 13, 13, 4078607603580495626, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 4222239006322673298, 4609557627690362042, 4609452023646430370, 21, 13, 13, 21, 4168714779946829530, 21, 4610111532693660978, 21, 13, 21, 13, 21, 4042666767047861714, 4610278743790789494, 4493079506577753054, 4610235141634834958, 13, 13, 4483869996789499146, 0, 4609249946030179442, 13, 4608915281977476762, 4608626058938188994, 4024608389212612490, 4609979806633231674, 13, 4447515744965429018, 4609460786099758922, 4609399788395939210, 4610076349084648350, 13, 13, 4609364440958043242, 0, 4609294441455452910, 4609012562601035034, 21, 4608749543199236966, 21, 21, 21, 21, 21, 21, 4610041739819033118, 4609689449295922346, 21, 4609426374084690718, 13, 3727098134151768170, 0, 13, 13, 4607829128339433626, 4608199302230238810, 13, 17, 4607715568469329826, 13, 13, 4536928031022328010, 4609038968025941738, 13, 13, 13, 4608643143647266826, 13, 13, 13, 13, 13, 13, 13, 0, 13, 4608371190772630786, 21, 13, 4607979798808512074, 21, 21, 21, 21, 21, 13, 21, 21, 13, 21, 13, 13] ++ tail
private theorem ok_root_0_5_5 (tail : List ℕ) : run_root_0_5 T5_5 (feed_root_0_5_5 tail) = some tail := by rfl

private def feed_root_0_5_6 (tail : List ℕ) := [0, 4231492496408225282, 4610138522796695742, 4608468608583607158, 21, 21, 21, 3836341211005248538, 4205768322423464286, 4384553311062468074] ++ tail
private theorem ok_root_0_5_6 (tail : List ℕ) : run_root_0_5 T5_6 (feed_root_0_5_6 tail) = some tail := by rfl

private def feed_root_0_5_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_5_7 (tail : List ℕ) : run_root_0_5 T5_7 (feed_root_0_5_7 tail) = some tail := by rfl

private def feed_root_0_5_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_5_8 (tail : List ℕ) : run_root_0_5 T5_8 (feed_root_0_5_8 tail) = some tail := by rfl

private def feed_root_0_5_9 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_5_9 (tail : List ℕ) : run_root_0_5 T5_9 (feed_root_0_5_9 tail) = some tail := by rfl

private def feed_root_0_5_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_5_10 (tail : List ℕ) : run_root_0_5 T5_10 (feed_root_0_5_10 tail) = some tail := by rfl

private def feed_root_0_5_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_5_11 (tail : List ℕ) : run_root_0_5 T5_11 (feed_root_0_5_11 tail) = some tail := by rfl

private def feed_root_0_5 (tail : List ℕ) := (feed_root_0_5_0 (feed_root_0_5_1 (feed_root_0_5_2 (feed_root_0_5_3 (feed_root_0_5_4 (feed_root_0_5_5 (feed_root_0_5_6 (feed_root_0_5_7 (feed_root_0_5_8 (feed_root_0_5_9 (feed_root_0_5_10 (feed_root_0_5_11 tail))))))))))))
private theorem ok_root_0_5 (tail : List ℕ) : run_root_0 T4_5 (feed_root_0_5 tail) = some tail := by
  have h12 : allH [] run_root_0_5 tail = some tail := rfl
  have h11 := prepend (f := run_root_0_5) (ok_root_0_5_11 _) h12
  have h10 := prepend (f := run_root_0_5) (ok_root_0_5_10 _) h11
  have h9 := prepend (f := run_root_0_5) (ok_root_0_5_9 _) h10
  have h8 := prepend (f := run_root_0_5) (ok_root_0_5_8 _) h9
  have h7 := prepend (f := run_root_0_5) (ok_root_0_5_7 _) h8
  have h6 := prepend (f := run_root_0_5) (ok_root_0_5_6 _) h7
  have h5 := prepend (f := run_root_0_5) (ok_root_0_5_5 _) h6
  have h4 := prepend (f := run_root_0_5) (ok_root_0_5_4 _) h5
  have h3 := prepend (f := run_root_0_5) (ok_root_0_5_3 _) h4
  have h2 := prepend (f := run_root_0_5) (ok_root_0_5_2 _) h3
  have h1 := prepend (f := run_root_0_5) (ok_root_0_5_1 _) h2
  have h0 := prepend (f := run_root_0_5) (ok_root_0_5_0 _) h1
  exact h0

private noncomputable def run_root_0_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_0.v).add T4_6.v).add v.v) T1_11 T2_4 T3_0 T4_6 v

private def feed_root_0_6_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_6_0 (tail : List ℕ) : run_root_0_6 T5_0 (feed_root_0_6_0 tail) = some tail := by rfl

private def feed_root_0_6_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_6_1 (tail : List ℕ) : run_root_0_6 T5_1 (feed_root_0_6_1 tail) = some tail := by rfl

private def feed_root_0_6_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_6_2 (tail : List ℕ) : run_root_0_6 T5_2 (feed_root_0_6_2 tail) = some tail := by rfl

private def feed_root_0_6_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_6_3 (tail : List ℕ) : run_root_0_6 T5_3 (feed_root_0_6_3 tail) = some tail := by rfl

private def feed_root_0_6_4 (tail : List ℕ) := [0, 0, 1729934207448874430, 4337834800879508162, 4607794987371112562] ++ tail
private theorem ok_root_0_6_4 (tail : List ℕ) : run_root_0_6 T5_4 (feed_root_0_6_4 tail) = some tail := by rfl

private def feed_root_0_6_5 (tail : List ℕ) := [0, 0, 4608653731528946494, 4608899463712850614, 0, 4445060411625980406, 2810253506577844154, 0, 17, 4003707806614011950, 3716172536475066374, 17, 3832570801512624622, 17, 3877888758110822406, 17, 3269620840385643366, 4445104593292779526, 3535483649688346630, 3986467747514351622, 17, 4237894784904036846, 3422743781502730758, 4220215183440207878, 17, 17, 17, 17, 17, 17, 3089477529624921346, 4066758897222771038, 17, 4481237935923926906, 0, 3815612618300592134, 4239218876377440262, 4229011381171699718, 4572049799089504262, 3716595265035083782, 4095130308391452678, 3805549247624094174, 4490404347895119878, 4167750793195163998, 21, 4608470048959574566, 21, 5, 21, 21, 4607304356316365102, 21, 21, 0, 17, 1730101625274763634, 2135567433032472002, 17, 17, 17, 2098817236127049514, 17, 17, 17, 610133935850462774, 1955971816476580730, 2433635972471068466, 483637055810477982, 1892081042622963198, 870973931165834510, 2495828834360760506, 2540177485737683234, 3098633936999126218, 17, 17, 17, 0, 3877606850184471382, 4607761760431481142, 4004130852884013062, 4346958087746207750, 2735, 4607480147747717742, 3994701183135359406, 4607735900265562174, 3598383312263463918, 4553146716029526278, 3922643280053108966, 4337422951288094726, 17, 4336973718957818550, 17, 4580168747417608238, 4607875895687820378, 21, 4608255351761293470, 21, 2735, 2735, 4607736098386395750, 4608320573861142998, 4282930369656882134, 21, 4607278581836021806, 21, 3985692527585355186, 4607558986159031118, 4327967031306576518, 4607726700428927334, 4012715350155671034, 4607524734414217990, 4607453167752250350, 3688454849493419954, 4318959037365577058, 4481089268195787606, 0, 4607735424035872814, 4580168781659717934, 4508735752756772870, 4229424933276778502, 4138815610432398070, 4608354989996049086, 21, 0, 21, 21, 21, 1, 4608051841826775558, 21, 4608184251490721886, 21, 21, 21, 4400851440229736454, 4607568022636323246, 21, 4607717972913192998, 1, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 1, 21, 21, 21, 21, 21, 4607938115915325854, 1, 4607787599273337478, 4607330391154934670, 21, 4607418897596146118, 4607313594023166854, 4607604122472726686, 4400023615951668802, 4174843969540326858, 3159620831483532254, 4609215676241978754, 0, 4401610744433481890, 4608811751378482706, 4607883695423232602, 0, 21, 21, 5, 21, 4608671236590909458, 21, 4608821899924354210, 21, 21, 21, 21, 21, 4607672768800941730, 21, 21, 21, 5, 21, 21, 21, 21, 21, 21, 5, 21, 21, 21, 21, 21, 4500018271751247714, 4608320140580205866, 4608085645075568450, 4608345446939133258, 4607338105770707098, 4607848613444150858, 4607497397391631922, 4607866892858254490, 5, 4608925731161127434, 21, 4609004535674435562, 21, 4608485617474480378, 21, 5, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608306577308210754, 4608236345860679018, 4608995748054762778, 4609294652143059926, 0, 4608006720183018658, 4436051674680756130, 4607514224672056770, 4607532469667767354, 4608722854657337074, 21, 4608164319729362978, 21, 21, 21, 4608687850339132578, 4607970535284918130, 4608226055304701418, 21, 0, 21, 4607743163315356818, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608130294729983266, 4607989651747792082] ++ tail
private theorem ok_root_0_6_5 (tail : List ℕ) : run_root_0_6 T5_5 (feed_root_0_6_5 tail) = some tail := by rfl

private def feed_root_0_6_6 (tail : List ℕ) := [0, 4175803795091546118, 21, 4608486124130739070] ++ tail
private theorem ok_root_0_6_6 (tail : List ℕ) : run_root_0_6 T5_6 (feed_root_0_6_6 tail) = some tail := by rfl

private def feed_root_0_6_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_6_7 (tail : List ℕ) : run_root_0_6 T5_7 (feed_root_0_6_7 tail) = some tail := by rfl

private def feed_root_0_6_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_6_8 (tail : List ℕ) : run_root_0_6 T5_8 (feed_root_0_6_8 tail) = some tail := by rfl

private def feed_root_0_6_9 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_6_9 (tail : List ℕ) : run_root_0_6 T5_9 (feed_root_0_6_9 tail) = some tail := by rfl

private def feed_root_0_6_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_6_10 (tail : List ℕ) : run_root_0_6 T5_10 (feed_root_0_6_10 tail) = some tail := by rfl

private def feed_root_0_6_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_6_11 (tail : List ℕ) : run_root_0_6 T5_11 (feed_root_0_6_11 tail) = some tail := by rfl

private def feed_root_0_6 (tail : List ℕ) := (feed_root_0_6_0 (feed_root_0_6_1 (feed_root_0_6_2 (feed_root_0_6_3 (feed_root_0_6_4 (feed_root_0_6_5 (feed_root_0_6_6 (feed_root_0_6_7 (feed_root_0_6_8 (feed_root_0_6_9 (feed_root_0_6_10 (feed_root_0_6_11 tail))))))))))))
private theorem ok_root_0_6 (tail : List ℕ) : run_root_0 T4_6 (feed_root_0_6 tail) = some tail := by
  have h12 : allH [] run_root_0_6 tail = some tail := rfl
  have h11 := prepend (f := run_root_0_6) (ok_root_0_6_11 _) h12
  have h10 := prepend (f := run_root_0_6) (ok_root_0_6_10 _) h11
  have h9 := prepend (f := run_root_0_6) (ok_root_0_6_9 _) h10
  have h8 := prepend (f := run_root_0_6) (ok_root_0_6_8 _) h9
  have h7 := prepend (f := run_root_0_6) (ok_root_0_6_7 _) h8
  have h6 := prepend (f := run_root_0_6) (ok_root_0_6_6 _) h7
  have h5 := prepend (f := run_root_0_6) (ok_root_0_6_5 _) h6
  have h4 := prepend (f := run_root_0_6) (ok_root_0_6_4 _) h5
  have h3 := prepend (f := run_root_0_6) (ok_root_0_6_3 _) h4
  have h2 := prepend (f := run_root_0_6) (ok_root_0_6_2 _) h3
  have h1 := prepend (f := run_root_0_6) (ok_root_0_6_1 _) h2
  have h0 := prepend (f := run_root_0_6) (ok_root_0_6_0 _) h1
  exact h0

private def feed_root_0_7 (tail : List ℕ) := [0] ++ tail
private theorem ok_root_0_7 (tail : List ℕ) : run_root_0 T4_7 (feed_root_0_7 tail) = some tail := by rfl

private def feed_root_0_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_8 (tail : List ℕ) : run_root_0 T4_8 (feed_root_0_8 tail) = some tail := by rfl

private def feed_root_0_9 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_9 (tail : List ℕ) : run_root_0 T4_9 (feed_root_0_9 tail) = some tail := by rfl

private def feed_root_0_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_10 (tail : List ℕ) : run_root_0 T4_10 (feed_root_0_10 tail) = some tail := by rfl

private def feed_root_0_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_0_11 (tail : List ℕ) : run_root_0 T4_11 (feed_root_0_11 tail) = some tail := by rfl

private def feed_root_0 (tail : List ℕ) := (feed_root_0_0 (feed_root_0_1 (feed_root_0_2 (feed_root_0_3 (feed_root_0_4 (feed_root_0_5 (feed_root_0_6 (feed_root_0_7 (feed_root_0_8 (feed_root_0_9 (feed_root_0_10 (feed_root_0_11 tail))))))))))))
private theorem ok_root_0 (tail : List ℕ) : run_root T3_0 (feed_root_0 tail) = some tail := by
  have h12 : allH [] run_root_0 tail = some tail := rfl
  have h11 := prepend (f := run_root_0) (ok_root_0_11 _) h12
  have h10 := prepend (f := run_root_0) (ok_root_0_10 _) h11
  have h9 := prepend (f := run_root_0) (ok_root_0_9 _) h10
  have h8 := prepend (f := run_root_0) (ok_root_0_8 _) h9
  have h7 := prepend (f := run_root_0) (ok_root_0_7 _) h8
  have h6 := prepend (f := run_root_0) (ok_root_0_6 _) h7
  have h5 := prepend (f := run_root_0) (ok_root_0_5 _) h6
  have h4 := prepend (f := run_root_0) (ok_root_0_4 _) h5
  have h3 := prepend (f := run_root_0) (ok_root_0_3 _) h4
  have h2 := prepend (f := run_root_0) (ok_root_0_2 _) h3
  have h1 := prepend (f := run_root_0) (ok_root_0_1 _) h2
  have h0 := prepend (f := run_root_0) (ok_root_0_0 _) h1
  exact h0

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add v.v) T1_11 T2_4 T3_1 v L5

private def feed_root_1_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_0 (tail : List ℕ) : run_root_1 T4_0 (feed_root_1_0 tail) = some tail := by rfl

private def feed_root_1_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_1 (tail : List ℕ) : run_root_1 T4_1 (feed_root_1_1 tail) = some tail := by rfl

private def feed_root_1_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_2 (tail : List ℕ) : run_root_1 T4_2 (feed_root_1_2 tail) = some tail := by rfl

private def feed_root_1_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_3 (tail : List ℕ) : run_root_1 T4_3 (feed_root_1_3 tail) = some tail := by rfl

private def feed_root_1_4 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_4 (tail : List ℕ) : run_root_1 T4_4 (feed_root_1_4 tail) = some tail := by rfl

private def feed_root_1_5 (tail : List ℕ) := [0, 1810452761434025822, 4201864132860398806, 4472079479319284466, 0, 0, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4562151556726541210, 3170540359451306970, 0, 17, 17, 17, 4463073863599920634, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4607847718737631522, 4012712990715210562, 4607839756010522354, 17, 17, 17, 4607602381473036146, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 4147822499761915274, 4607374714140242774, 3895621143673931370, 4607839000226318610, 4607514713057306314, 4607945996094965066, 4535132109805578090, 4436052309162329738, 3634412065191700722, 17, 0, 4608304372985072514, 4463072554438463070, 0, 4085996320486780534, 4608590855151593930, 4608084891293412558, 4608547652217825242, 4607645391149280502, 4608314701521831986, 17, 4608023395885529410, 4526122888556628770, 4607971422615996218, 17, 17, 21, 4609215145877064902, 21, 1, 21, 4077270596334529846, 21, 21, 21, 4607996955915373570, 21, 3931648764198128838, 4607461712812468770, 13, 4165835073832307586, 4607513691534297346, 17, 17, 4608520281316969646, 4608731932507556306, 4608102106557950890, 4608423738967451978, 4607988800128649642, 0, 4608625893846903210, 4608288322335598570, 21, 4607919375568635994, 4607883453472991098, 21, 4607488058414802938, 21, 21, 21, 4608244127038400658, 4607215603036588490, 0, 17, 17, 13, 4608190359378725082, 17, 13, 0, 17, 21, 21, 13, 0, 4608218459869210578] ++ tail
private theorem ok_root_1_5 (tail : List ℕ) : run_root_1 T4_5 (feed_root_1_5 tail) = some tail := by rfl

private noncomputable def run_root_1_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_6.v).add v.v) T1_11 T2_4 T3_1 T4_6 v

private def feed_root_1_6_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_6_0 (tail : List ℕ) : run_root_1_6 T5_0 (feed_root_1_6_0 tail) = some tail := by rfl

private def feed_root_1_6_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_6_1 (tail : List ℕ) : run_root_1_6 T5_1 (feed_root_1_6_1 tail) = some tail := by rfl

private def feed_root_1_6_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_6_2 (tail : List ℕ) : run_root_1_6 T5_2 (feed_root_1_6_2 tail) = some tail := by rfl

private def feed_root_1_6_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_6_3 (tail : List ℕ) : run_root_1_6 T5_3 (feed_root_1_6_3 tail) = some tail := by rfl

private def feed_root_1_6_4 (tail : List ℕ) := [0, 0, 17, 17, 17, 17, 17, 2765218252968044682, 17, 17, 17, 3805548645702327226, 4039798442829027794, 3517318500909255394, 3499304716806023682, 4003706342112881066, 3985692819793102858, 17, 17] ++ tail
private theorem ok_root_1_6_4 (tail : List ℕ) : run_root_1_6 T5_4 (feed_root_1_6_4 tail) = some tail := by rfl

private def feed_root_1_6_5 (tail : List ℕ) := [0, 0, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4327967296941097142, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2855290202516039266, 3706470797790159710, 17, 17, 17, 3535333917159023770, 17, 17, 17, 17, 17, 2585073022902983726, 0, 17, 4607225000627241854, 3769520797604152286, 4607480701622255958, 17, 17, 17, 4607278339649815126, 17, 17, 17, 17, 17, 17, 17, 17, 2735, 4607928455821550786, 4607287299613058030, 4608087399818527438, 17, 4607699800071898482, 4363995913201599850, 4607867462869279638, 17, 4607339040649176106, 17, 4607515520947323478, 17, 17, 17, 17, 3535333642984621898, 4391017837768795210, 17, 3922642870513051490, 3377707586871461858, 4111794600390313338, 17, 17, 17, 4129808496975905978, 17, 17, 17, 17, 0, 4174844849212334894, 4607375483052466350, 4373003928676663382, 1, 3958672101164803178, 4544140524536336862, 4147823835328766486, 4427346293713428510, 17, 4075765700779188782, 17, 17, 4607427615524291722, 4607832407228908326, 4607524956822200958, 4607885707953201454, 4526125567839970658, 4607586365304759294, 4607252440744887142, 4607657146583704110, 4373002618795525314, 4607304448923665166, 4481089529585255142, 4607375277338239302, 17, 4481089443015255058, 4282931137156260874, 4580169064406303294, 0, 13, 13, 13, 4039737557222593666, 13, 13, 13, 4391017734949880510, 17, 17, 4255910295423304334, 0, 17, 17, 17, 17, 17, 17, 4003708148910523954, 17, 0, 17, 4039737349505909574, 4363996049697424946, 4526126057298437210, 4607542822792061734, 17, 3670441828653598162, 4210874195751838574, 3922642321537214226, 3877606634417292890, 3967678816001951050, 4030729472660792370, 17, 17, 17, 3967679103462974594, 0, 4418038057199991602, 0, 4608200610827299090, 21, 4608390766410180034, 21, 4607787297111411090, 4608337318987056738, 4608016889113364106, 4608425812669080746, 4607276884133570474, 21, 4607550516583408818, 21, 17, 4607787460480222666, 17, 4607893537712243746, 21, 21, 21, 21, 4608794217498135074, 21, 4608856606452705162, 21, 21, 21, 21, 21, 4608024379465640234, 21, 21, 21, 4607304600125962298, 4607867420526634450, 3985692827418577594, 4607409718114183218, 4255909505215539354, 4607524587211327074, 4138814554062555458, 4607373890382071570, 4327966502882420522, 4607436098746852690, 17, 4409031071990392738, 17, 4526125177748211202, 4608371894642277058, 4608565648695928930, 4608522269702063858, 4607875344313379570, 4608227359434999986, 4607972737201109250, 4608227840680748874, 4607918526812309946, 4608217902734976962, 4607936952263616466, 21, 4607408756716546578, 4607848801475053618, 4607506192428181562, 4607840529485235906, 0, 4608130817424647714, 21, 4608113788055209090, 21, 4607823271556318898, 4608087364439860634, 4607850102434866474, 4608070176223798298, 4607699560220124602, 21, 4607682517890352178, 21, 4607374387910805074, 4607638493725320514, 4607418815178147034, 21, 21, 21, 21, 21, 4608407859395299226, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 4608034950188459066, 4607278829877966410, 13, 4607260628343825682, 4607612411516199902, 17, 4607322268993782898, 4608307319272588802, 21, 4607700153243272858, 21, 0, 13, 13, 13, 4607788419016221406, 4607551044470317958, 21, 21, 21, 21, 21, 0, 4589175683147999346, 17, 4607322388342851282, 17, 17, 17, 4608025693372852098, 4607567652567959650, 17, 4607612019726714650, 4607348420282181570, 0, 13, 13, 17, 17, 17, 4608131482955335250, 17, 4607735440057722338, 4607507072234145298, 0, 17, 17, 17, 17, 17, 17, 17, 17, 4607583983488641282, 21, 21, 21, 17, 17, 17, 21, 17, 4607760008227456746, 17, 21, 17, 17, 17, 17, 0, 4607347536471532922, 21, 4607339281577788422, 21, 17, 17, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 17, 21, 4607435815446742498, 4607330451216835986, 4336973254907627546, 4363995093089306538, 4373002532946060962, 4490096320683591170] ++ tail
private theorem ok_root_1_6_5 (tail : List ℕ) : run_root_1_6 T5_5 (feed_root_1_6_5 tail) = some tail := by rfl

private def feed_root_1_6_6 (tail : List ℕ) := [0, 4003928763991179942, 1, 4174933608012432294, 4040247832063074742, 4607489874661074338, 4607516658412471214, 4607410803835201186, 4607490166668526786, 4472081793417414146, 4436053541892785226, 4291938396481512754] ++ tail
private theorem ok_root_1_6_6 (tail : List ℕ) : run_root_1_6 T5_6 (feed_root_1_6_6 tail) = some tail := by rfl

private def feed_root_1_6_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_6_7 (tail : List ℕ) : run_root_1_6 T5_7 (feed_root_1_6_7 tail) = some tail := by rfl

private def feed_root_1_6_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_6_8 (tail : List ℕ) : run_root_1_6 T5_8 (feed_root_1_6_8 tail) = some tail := by rfl

private def feed_root_1_6_9 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_6_9 (tail : List ℕ) : run_root_1_6 T5_9 (feed_root_1_6_9 tail) = some tail := by rfl

private def feed_root_1_6_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_6_10 (tail : List ℕ) : run_root_1_6 T5_10 (feed_root_1_6_10 tail) = some tail := by rfl

private def feed_root_1_6_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_6_11 (tail : List ℕ) : run_root_1_6 T5_11 (feed_root_1_6_11 tail) = some tail := by rfl

private def feed_root_1_6 (tail : List ℕ) := (feed_root_1_6_0 (feed_root_1_6_1 (feed_root_1_6_2 (feed_root_1_6_3 (feed_root_1_6_4 (feed_root_1_6_5 (feed_root_1_6_6 (feed_root_1_6_7 (feed_root_1_6_8 (feed_root_1_6_9 (feed_root_1_6_10 (feed_root_1_6_11 tail))))))))))))
private theorem ok_root_1_6 (tail : List ℕ) : run_root_1 T4_6 (feed_root_1_6 tail) = some tail := by
  have h12 : allH [] run_root_1_6 tail = some tail := rfl
  have h11 := prepend (f := run_root_1_6) (ok_root_1_6_11 _) h12
  have h10 := prepend (f := run_root_1_6) (ok_root_1_6_10 _) h11
  have h9 := prepend (f := run_root_1_6) (ok_root_1_6_9 _) h10
  have h8 := prepend (f := run_root_1_6) (ok_root_1_6_8 _) h9
  have h7 := prepend (f := run_root_1_6) (ok_root_1_6_7 _) h8
  have h6 := prepend (f := run_root_1_6) (ok_root_1_6_6 _) h7
  have h5 := prepend (f := run_root_1_6) (ok_root_1_6_5 _) h6
  have h4 := prepend (f := run_root_1_6) (ok_root_1_6_4 _) h5
  have h3 := prepend (f := run_root_1_6) (ok_root_1_6_3 _) h4
  have h2 := prepend (f := run_root_1_6) (ok_root_1_6_2 _) h3
  have h1 := prepend (f := run_root_1_6) (ok_root_1_6_1 _) h2
  have h0 := prepend (f := run_root_1_6) (ok_root_1_6_0 _) h1
  exact h0

private def feed_root_1_7 (tail : List ℕ) := [3134514101414729498, 0, 13, 13, 4607700904694727850, 13, 4598183111381926986, 4607348640126657494, 3734425227462352902] ++ tail
private theorem ok_root_1_7 (tail : List ℕ) : run_root_1 T4_7 (feed_root_1_7 tail) = some tail := by rfl

private def feed_root_1_8 (tail : List ℕ) := [3262290580688638110] ++ tail
private theorem ok_root_1_8 (tail : List ℕ) : run_root_1 T4_8 (feed_root_1_8 tail) = some tail := by rfl

private def feed_root_1_9 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_9 (tail : List ℕ) : run_root_1 T4_9 (feed_root_1_9 tail) = some tail := by rfl

private def feed_root_1_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_10 (tail : List ℕ) : run_root_1 T4_10 (feed_root_1_10 tail) = some tail := by rfl

private def feed_root_1_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_1_11 (tail : List ℕ) : run_root_1 T4_11 (feed_root_1_11 tail) = some tail := by rfl

private def feed_root_1 (tail : List ℕ) := (feed_root_1_0 (feed_root_1_1 (feed_root_1_2 (feed_root_1_3 (feed_root_1_4 (feed_root_1_5 (feed_root_1_6 (feed_root_1_7 (feed_root_1_8 (feed_root_1_9 (feed_root_1_10 (feed_root_1_11 tail))))))))))))
private theorem ok_root_1 (tail : List ℕ) : run_root T3_1 (feed_root_1 tail) = some tail := by
  have h12 : allH [] run_root_1 tail = some tail := rfl
  have h11 := prepend (f := run_root_1) (ok_root_1_11 _) h12
  have h10 := prepend (f := run_root_1) (ok_root_1_10 _) h11
  have h9 := prepend (f := run_root_1) (ok_root_1_9 _) h10
  have h8 := prepend (f := run_root_1) (ok_root_1_8 _) h9
  have h7 := prepend (f := run_root_1) (ok_root_1_7 _) h8
  have h6 := prepend (f := run_root_1) (ok_root_1_6 _) h7
  have h5 := prepend (f := run_root_1) (ok_root_1_5 _) h6
  have h4 := prepend (f := run_root_1) (ok_root_1_4 _) h5
  have h3 := prepend (f := run_root_1) (ok_root_1_3 _) h4
  have h2 := prepend (f := run_root_1) (ok_root_1_2 _) h3
  have h1 := prepend (f := run_root_1) (ok_root_1_1 _) h2
  have h0 := prepend (f := run_root_1) (ok_root_1_0 _) h1
  exact h0

private def feed_root_2 (tail : List ℕ) := [1060988541391219862, 564721069528428542, 1335135423427448294, 0, 0, 3580369672646051482, 4273924426957407290, 4571161478297642858, 4607559771084719746, 17, 4418038752147220082, 0, 0, 0, 4607304625008444490, 4607701350802251782, 3510559576154763270, 2407344652771559834, 9] ++ tail
private theorem ok_root_2 (tail : List ℕ) : run_root T3_2 (feed_root_2 tail) = some tail := by rfl

private def feed_root_3 (tail : List ℕ) := [0, 0, 0, 0, 7005011165113766, 6626302709427726, 7216485796064966, 0, 0, 0, 2110063062540020698] ++ tail
private theorem ok_root_3 (tail : List ℕ) : run_root T3_3 (feed_root_3 tail) = some tail := by rfl

private def feed_root_4 (tail : List ℕ) := [0, 620634048566971710, 0, 0, 21, 7638273612828022, 7268245608951110, 0, 0, 0, 268914162798902558, 311474059864923934, 13, 2631527157714913802, 0, 0, 2855288120510048402, 0, 0, 2972382878276961874, 17] ++ tail
private theorem ok_root_4 (tail : List ℕ) : run_root T3_4 (feed_root_4 tail) = some tail := by rfl

private def feed_root_5 (tail : List ℕ) := [175638193378556186, 0, 8185837755885786, 2786039326924622226, 5974380097223482, 907660050685868714, 2839070972229741098, 0, 5806486285061622, 2830098957188196554, 3526323748080609578, 0, 2522152809372404490, 2305997963041696722, 9, 0, 3377706501381719634, 3188555145275148410] ++ tail
private theorem ok_root_5 (tail : List ℕ) : run_root T3_5 (feed_root_5 tail) = some tail := by rfl

private def feed_root_6 (tail : List ℕ) := [0] ++ tail
private theorem ok_root_6 (tail : List ℕ) : run_root T3_6 (feed_root_6 tail) = some tail := by rfl

private def feed_root_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_7 (tail : List ℕ) : run_root T3_7 (feed_root_7 tail) = some tail := by rfl

private def feed_root_8 (tail : List ℕ) := [1578806338329792542, 13] ++ tail
private theorem ok_root_8 (tail : List ℕ) : run_root T3_8 (feed_root_8 tail) = some tail := by rfl

private def feed_root_9 (tail : List ℕ) := [0, 0, 509469707390200274, 0, 1790321588005946038] ++ tail
private theorem ok_root_9 (tail : List ℕ) : run_root T3_9 (feed_root_9 tail) = some tail := by rfl

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_4.v).add T3_10.v).add v.v) T1_11 T2_4 T3_10 v L5

private def feed_root_10_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_0 (tail : List ℕ) : run_root_10 T4_0 (feed_root_10_0 tail) = some tail := by rfl

private def feed_root_10_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_1 (tail : List ℕ) : run_root_10 T4_1 (feed_root_10_1 tail) = some tail := by rfl

private def feed_root_10_2 (tail : List ℕ) := [21, 0, 4564931296496618, 4555920103189638, 0] ++ tail
private theorem ok_root_10_2 (tail : List ℕ) : run_root_10 T4_2 (feed_root_10_2 tail) = some tail := by rfl

private noncomputable def run_root_10_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_10.v).add T4_3.v).add v.v) T1_11 T2_4 T3_10 T4_3 v

private def feed_root_10_3_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_3_0 (tail : List ℕ) : run_root_10_3 T5_0 (feed_root_10_3_0 tail) = some tail := by rfl

private def feed_root_10_3_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_3_1 (tail : List ℕ) : run_root_10_3 T5_1 (feed_root_10_3_1 tail) = some tail := by rfl

private def feed_root_10_3_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_3_2 (tail : List ℕ) : run_root_10_3 T5_2 (feed_root_10_3_2 tail) = some tail := by rfl

private def feed_root_10_3_3 (tail : List ℕ) := [6749355123813210] ++ tail
private theorem ok_root_10_3_3 (tail : List ℕ) : run_root_10_3 T5_3 (feed_root_10_3_3 tail) = some tail := by rfl

private def feed_root_10_3_4 (tail : List ℕ) := [0, 21, 103653159692798906, 401216190339525410, 21, 49548116409183358, 21, 0, 21, 337778269583051770, 464072607899118386, 553950377085480166, 535935936070544598, 21, 21, 21, 21, 5738951622077526, 5941382414359530, 5602096591752558, 5791170010697022, 21, 21, 21, 21, 21, 21, 21, 0, 21, 21, 140996972231728150, 6011389438635118, 0, 21, 5, 21, 6776323272719630, 21, 21, 21, 21, 21, 21, 21] ++ tail
private theorem ok_root_10_3_4 (tail : List ℕ) : run_root_10_3 T5_4 (feed_root_10_3_4 tail) = some tail := by rfl

private def feed_root_10_3_5 (tail : List ℕ) := [0, 1215980471252986306, 1495441366033057882, 2585840240888955750, 0, 17, 13, 17, 427850450556455130, 17, 13, 662037621486325142, 13, 5197905286228794, 2467980719564449986, 0, 1621304051026921810, 17, 1783433818394740778, 2720182583271597458, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 9, 17, 17, 17, 17, 17, 17, 17, 815897787413940810, 2206771848419231290, 17, 17, 17, 17, 17, 17, 536788925366995242, 17, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 13, 17, 13, 17, 17, 17, 17, 17, 13, 17, 13, 17, 17, 17, 17, 472886636177557426, 1693362108800435450, 662196270779033106, 1927725357618938606, 842181040723782026, 17, 950267475065677970, 2080671015287424522, 914943206600395386, 13, 1180981040413071626, 13, 644023335165586734, 2224786811922819554, 0, 5940712433319190, 1540767632986327290, 6380637712055258, 1586432550359316274, 5354874499329966, 1639317834882436118, 5807925189766798, 2739, 6019666767498002, 752505757384845162, 6336429463538202, 879213477721499066, 5522017463880998, 1031331868498774674, 5843135248395342, 1261016175645288758, 7181089705794854, 13, 259646491688180674, 1371746101006178450, 6696595828408094, 555204974096171006, 7039669548596798, 2739, 6960959861005154, 13, 7216119824390810, 637483646575884122, 6538197590322430, 5642254171016374, 6802114992041046, 2747, 0, 13, 13, 13, 13, 17, 17, 2739, 4607217419657159222, 13, 13, 13, 13, 17, 13, 2747, 17, 13, 13, 13, 3099558459462994074, 13, 2739, 13, 13, 13, 13, 2333656252491671330, 13, 2747, 13, 5611863398000794, 13, 249074567347660578, 13, 5259538435730058, 1130623406843848642, 0, 21, 5013764246365658, 6406660651804922, 293842197598176362, 21, 373806383510776146, 5966280467155682, 247943247906228218, 21, 21, 21, 23947019653620646, 21, 21, 21, 5197352808466122, 21, 13, 21, 24932525013931538, 21, 5870489035696706, 21, 6213605781031186, 21, 13, 21, 6935297775895906, 21, 21, 21, 6354094178453474, 0, 13, 13, 13, 13, 17, 13, 2143721633426097006, 17, 13, 13, 17, 13, 1513217840704180646, 17, 13, 13, 13, 1585970754081146274, 13, 2747, 13, 13, 13, 13, 13, 13, 960493774443152022, 13, 0, 17, 13, 13, 3670741556570252482, 2747855477267939966, 5286331016292106, 392921474528249194, 5092558928152762, 0, 21, 5004332330919650, 21, 6389948414477778, 13, 21, 185474415959627138, 6081629758261210, 482958282339459982, 1477901955948724838, 1352641193355811002, 491965480292797646, 0, 13, 934466134818855426, 13, 168194490401664542, 1856973980760148690, 0, 269084741716679870, 13, 5, 13, 7602842022321902, 791212636065767006, 16873932984426038, 1115603321772579826, 7620765239810994, 13, 7840736527776530, 13, 7259665806167294, 7243245407608070, 7470789461531766, 7639095891319746, 1291687746401737618, 13, 21, 13, 7976727699913902, 458601315560332178, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 15863752550225994, 13, 6380893646007034, 13, 0, 21, 13, 21, 13, 21, 6978907837729490, 21, 7269222225816034, 21, 13, 21, 13, 21, 21, 21, 21, 13, 13, 13, 21, 13, 21, 8003798610492050, 13, 21, 13, 21, 13, 21, 21, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 376872889405676934, 13, 21, 7374903528532730, 13, 0, 13, 13, 177588719062730194, 6336775742523746, 0, 13, 21, 13, 21, 13, 21, 168827809603921122, 21, 6988047672083430, 21, 21, 13, 21, 13, 0, 13] ++ tail
private theorem ok_root_10_3_5 (tail : List ℕ) : run_root_10_3 T5_5 (feed_root_10_3_5 tail) = some tail := by rfl

private def feed_root_10_3_6 (tail : List ℕ) := [0] ++ tail
private theorem ok_root_10_3_6 (tail : List ℕ) : run_root_10_3 T5_6 (feed_root_10_3_6 tail) = some tail := by rfl

private def feed_root_10_3_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_3_7 (tail : List ℕ) : run_root_10_3 T5_7 (feed_root_10_3_7 tail) = some tail := by rfl

private def feed_root_10_3_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_3_8 (tail : List ℕ) : run_root_10_3 T5_8 (feed_root_10_3_8 tail) = some tail := by rfl

private def feed_root_10_3_9 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_3_9 (tail : List ℕ) : run_root_10_3 T5_9 (feed_root_10_3_9 tail) = some tail := by rfl

private def feed_root_10_3_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_3_10 (tail : List ℕ) : run_root_10_3 T5_10 (feed_root_10_3_10 tail) = some tail := by rfl

private def feed_root_10_3_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_3_11 (tail : List ℕ) : run_root_10_3 T5_11 (feed_root_10_3_11 tail) = some tail := by rfl

private def feed_root_10_3 (tail : List ℕ) := (feed_root_10_3_0 (feed_root_10_3_1 (feed_root_10_3_2 (feed_root_10_3_3 (feed_root_10_3_4 (feed_root_10_3_5 (feed_root_10_3_6 (feed_root_10_3_7 (feed_root_10_3_8 (feed_root_10_3_9 (feed_root_10_3_10 (feed_root_10_3_11 tail))))))))))))
private theorem ok_root_10_3 (tail : List ℕ) : run_root_10 T4_3 (feed_root_10_3 tail) = some tail := by
  have h12 : allH [] run_root_10_3 tail = some tail := rfl
  have h11 := prepend (f := run_root_10_3) (ok_root_10_3_11 _) h12
  have h10 := prepend (f := run_root_10_3) (ok_root_10_3_10 _) h11
  have h9 := prepend (f := run_root_10_3) (ok_root_10_3_9 _) h10
  have h8 := prepend (f := run_root_10_3) (ok_root_10_3_8 _) h9
  have h7 := prepend (f := run_root_10_3) (ok_root_10_3_7 _) h8
  have h6 := prepend (f := run_root_10_3) (ok_root_10_3_6 _) h7
  have h5 := prepend (f := run_root_10_3) (ok_root_10_3_5 _) h6
  have h4 := prepend (f := run_root_10_3) (ok_root_10_3_4 _) h5
  have h3 := prepend (f := run_root_10_3) (ok_root_10_3_3 _) h4
  have h2 := prepend (f := run_root_10_3) (ok_root_10_3_2 _) h3
  have h1 := prepend (f := run_root_10_3) (ok_root_10_3_1 _) h2
  have h0 := prepend (f := run_root_10_3) (ok_root_10_3_0 _) h1
  exact h0

private noncomputable def run_root_10_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_10.v).add T4_4.v).add v.v) T1_11 T2_4 T3_10 T4_4 v

private def feed_root_10_4_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_4_0 (tail : List ℕ) : run_root_10_4 T5_0 (feed_root_10_4_0 tail) = some tail := by rfl

private def feed_root_10_4_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_4_1 (tail : List ℕ) : run_root_10_4 T5_1 (feed_root_10_4_1 tail) = some tail := by rfl

private def feed_root_10_4_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_4_2 (tail : List ℕ) : run_root_10_4 T5_2 (feed_root_10_4_2 tail) = some tail := by rfl

private def feed_root_10_4_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_4_3 (tail : List ℕ) : run_root_10_4 T5_3 (feed_root_10_4_3 tail) = some tail := by rfl

private def feed_root_10_4_4 (tail : List ℕ) := [0, 0, 869615527500417994, 357617891878640330, 6063815037295886, 574018509323901858, 6353892339632786, 0, 21, 6477797615074510, 336831255407163014] ++ tail
private theorem ok_root_10_4_4 (tail : List ℕ) : run_root_10_4 T5_4 (feed_root_10_4_4 tail) = some tail := by rfl

private def feed_root_10_4_5 (tail : List ℕ) := [0, 2234876130002359418, 0, 2098686093561730618, 3161535699431473862, 0, 17, 17, 17, 17, 9, 17, 987540451681659106, 2215981796478346266, 2261721523143103182, 906004268549000034, 2206771053967968194, 1032558263064078842, 2207008875357922818, 9, 1711780725014692742, 9, 671852358197561914, 17, 1774768821297481034, 0, 17, 17, 17, 17, 17, 17, 17, 3634413694330101822, 17, 3423509591614742534, 3788547142040043526, 17, 17, 3562355301520769566, 4301077761384357894, 3044626629363195910, 17, 2946215777396441094, 17, 17, 3062455700168270222, 17, 2666270518592616162, 3706470361032213334, 1121404338667865874, 2368901520661251062, 2882312127851339846, 1559692427806201666, 2703571548036068310, 0, 313056455315954210, 1677076289229534594, 736693835702212762, 1839689471935648882, 159405430559907062, 2739, 403013381428468546, 1577715004495517466, 60696443463891194, 1068914418069034034, 9, 1272042594272490230, 6159915090758498, 2739, 213668691623008786, 1140742480590882314, 5, 1579131311514195802, 5, 7382820557192534, 2739, 439895527673305986, 1488988512395991170, 7480148878432706, 799956281057154554, 178819339447703738, 1115401580066116874, 7057287815166882, 2739, 7321325433993930, 538571186175481682, 0, 3135961092410290726, 13, 3091329716675334446, 13, 2739, 4607595763787169918, 3509218902205657486, 4274944955108728838, 2658456386967912710, 13, 2676866609855995942, 13, 2739, 3941036459362328582, 2855941870022336582, 3671436002366398470, 13, 13, 13, 13, 2739, 13, 2965844653099750366, 4032837124126314782, 13, 13, 13, 13, 2739, 13, 2371061639526683294, 3582248463398993926, 2010130679483865058, 3734434068411019790, 609731973695440202, 1893249070744920510, 0, 6644309991614474, 636630246230434646, 898226078480368198, 6195090747517466, 581869310127916682, 834541557546353986, 357600394401817262, 21, 329918338042234282, 573473439338161298, 7295263371540690, 259436365186954442, 7515333385041906, 529898633525801902, 6916498770922106, 6574409180694450, 7127742609881538, 51980065034663450, 21, 7216987802567686, 106569064872948366, 21, 6609318608299714, 21, 6882221123495274, 0, 2199124375269900294, 13, 2280602387382607878, 2170743738629455990, 3342277371073609734, 2252600008520032262, 3207670613710036998, 1830075221619638278, 1612728161633419270, 2874193083546542086, 1829560461635723270, 1, 13, 13, 13, 13, 1739664888375665602, 13, 1821481747906527582, 3046284648844673030, 13, 13, 13, 1114038374552887614, 13, 1308080186823696406, 2650038035858661382, 762748275795121594, 2343248342644277254, 0, 3805549646280049542, 4418127345938726918, 4031398963219964430, 4221231484521144326, 3045506409361104902, 1, 4546131155144937614, 3673039902386798598, 0, 6231283950806650, 879613699460423942, 6521770313802762, 1614262881826742278, 2226655484413755398, 2092093326130943402, 0, 5, 13, 0, 5, 5, 1345365853218019930, 5, 5, 13, 5, 7690760720137186, 458165909811370482, 7915181560650554, 845536870161979530, 5, 5, 5, 791832272004192826, 5, 0, 13, 13, 2579247352984377130, 13, 2534290238558180922, 13, 13, 13, 13, 13, 2002584505768359370, 13, 2047893181336425610, 13, 13, 13, 5, 13, 13, 13, 13, 13, 1750065186095503602, 2893900901573989706, 358489168240187050, 13, 0, 7770299311888746, 13, 5, 548532975642350970, 7435596772350666, 7568401397020874, 7620417972525626, 7889656687490962, 21, 13, 8136351094715458, 21, 7357037550954442, 21, 7603500205561530, 13, 21, 8258971534219698, 8003142239525538, 323554831602030746, 13, 21, 7898065609193634, 21, 8126901705455554, 0, 13, 13, 13, 1425939035998540938, 13, 1534289310181282654, 13, 13, 13, 13, 889957904219980622, 13, 1061340980932768294, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16496908939826978, 1894330989976121814, 5, 2191955428621949114, 7744468669725234, 1219345198514665082, 494471732304812210, 1670202141018444806, 0, 13, 13, 13, 13, 13, 13, 3209811290218304658, 3502892882725019654, 0, 13, 6970017834608538, 538483619247669902, 7357200944424418, 1115392817977950214, 21, 7340209597833438, 7506544779782290, 386298015177458746, 7933293073725242, 846166554882003318, 21, 7960196188013270, 431747205156241414, 2222843073109266578, 2102704416474038278, 2795853888914186246] ++ tail
private theorem ok_root_10_4_5 (tail : List ℕ) : run_root_10_4 T5_5 (feed_root_10_4_5 tail) = some tail := by rfl

private def feed_root_10_4_6 (tail : List ℕ) := [0] ++ tail
private theorem ok_root_10_4_6 (tail : List ℕ) : run_root_10_4 T5_6 (feed_root_10_4_6 tail) = some tail := by rfl

private def feed_root_10_4_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_4_7 (tail : List ℕ) : run_root_10_4 T5_7 (feed_root_10_4_7 tail) = some tail := by rfl

private def feed_root_10_4_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_4_8 (tail : List ℕ) : run_root_10_4 T5_8 (feed_root_10_4_8 tail) = some tail := by rfl

private def feed_root_10_4_9 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_4_9 (tail : List ℕ) : run_root_10_4 T5_9 (feed_root_10_4_9 tail) = some tail := by rfl

private def feed_root_10_4_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_4_10 (tail : List ℕ) : run_root_10_4 T5_10 (feed_root_10_4_10 tail) = some tail := by rfl

private def feed_root_10_4_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_4_11 (tail : List ℕ) : run_root_10_4 T5_11 (feed_root_10_4_11 tail) = some tail := by rfl

private def feed_root_10_4 (tail : List ℕ) := (feed_root_10_4_0 (feed_root_10_4_1 (feed_root_10_4_2 (feed_root_10_4_3 (feed_root_10_4_4 (feed_root_10_4_5 (feed_root_10_4_6 (feed_root_10_4_7 (feed_root_10_4_8 (feed_root_10_4_9 (feed_root_10_4_10 (feed_root_10_4_11 tail))))))))))))
private theorem ok_root_10_4 (tail : List ℕ) : run_root_10 T4_4 (feed_root_10_4 tail) = some tail := by
  have h12 : allH [] run_root_10_4 tail = some tail := rfl
  have h11 := prepend (f := run_root_10_4) (ok_root_10_4_11 _) h12
  have h10 := prepend (f := run_root_10_4) (ok_root_10_4_10 _) h11
  have h9 := prepend (f := run_root_10_4) (ok_root_10_4_9 _) h10
  have h8 := prepend (f := run_root_10_4) (ok_root_10_4_8 _) h9
  have h7 := prepend (f := run_root_10_4) (ok_root_10_4_7 _) h8
  have h6 := prepend (f := run_root_10_4) (ok_root_10_4_6 _) h7
  have h5 := prepend (f := run_root_10_4) (ok_root_10_4_5 _) h6
  have h4 := prepend (f := run_root_10_4) (ok_root_10_4_4 _) h5
  have h3 := prepend (f := run_root_10_4) (ok_root_10_4_3 _) h4
  have h2 := prepend (f := run_root_10_4) (ok_root_10_4_2 _) h3
  have h1 := prepend (f := run_root_10_4) (ok_root_10_4_1 _) h2
  have h0 := prepend (f := run_root_10_4) (ok_root_10_4_0 _) h1
  exact h0

private def feed_root_10_5 (tail : List ℕ) := [0] ++ tail
private theorem ok_root_10_5 (tail : List ℕ) : run_root_10 T4_5 (feed_root_10_5 tail) = some tail := by rfl

private def feed_root_10_6 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_6 (tail : List ℕ) : run_root_10 T4_6 (feed_root_10_6 tail) = some tail := by rfl

private def feed_root_10_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_7 (tail : List ℕ) : run_root_10 T4_7 (feed_root_10_7 tail) = some tail := by rfl

private def feed_root_10_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_8 (tail : List ℕ) : run_root_10 T4_8 (feed_root_10_8 tail) = some tail := by rfl

private def feed_root_10_9 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_9 (tail : List ℕ) : run_root_10 T4_9 (feed_root_10_9 tail) = some tail := by rfl

private def feed_root_10_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_10 (tail : List ℕ) : run_root_10 T4_10 (feed_root_10_10 tail) = some tail := by rfl

private def feed_root_10_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_10_11 (tail : List ℕ) : run_root_10 T4_11 (feed_root_10_11 tail) = some tail := by rfl

private def feed_root_10 (tail : List ℕ) := (feed_root_10_0 (feed_root_10_1 (feed_root_10_2 (feed_root_10_3 (feed_root_10_4 (feed_root_10_5 (feed_root_10_6 (feed_root_10_7 (feed_root_10_8 (feed_root_10_9 (feed_root_10_10 (feed_root_10_11 tail))))))))))))
private theorem ok_root_10 (tail : List ℕ) : run_root T3_10 (feed_root_10 tail) = some tail := by
  have h12 : allH [] run_root_10 tail = some tail := rfl
  have h11 := prepend (f := run_root_10) (ok_root_10_11 _) h12
  have h10 := prepend (f := run_root_10) (ok_root_10_10 _) h11
  have h9 := prepend (f := run_root_10) (ok_root_10_9 _) h10
  have h8 := prepend (f := run_root_10) (ok_root_10_8 _) h9
  have h7 := prepend (f := run_root_10) (ok_root_10_7 _) h8
  have h6 := prepend (f := run_root_10) (ok_root_10_6 _) h7
  have h5 := prepend (f := run_root_10) (ok_root_10_5 _) h6
  have h4 := prepend (f := run_root_10) (ok_root_10_4 _) h5
  have h3 := prepend (f := run_root_10) (ok_root_10_3 _) h4
  have h2 := prepend (f := run_root_10) (ok_root_10_2 _) h3
  have h1 := prepend (f := run_root_10) (ok_root_10_1 _) h2
  have h0 := prepend (f := run_root_10) (ok_root_10_0 _) h1
  exact h0

private noncomputable def run_root_11 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_4.v).add T3_11.v).add v.v) T1_11 T2_4 T3_11 v L5

private def feed_root_11_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_0 (tail : List ℕ) : run_root_11 T4_0 (feed_root_11_0 tail) = some tail := by rfl

private def feed_root_11_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_1 (tail : List ℕ) : run_root_11 T4_1 (feed_root_11_1 tail) = some tail := by rfl

private def feed_root_11_2 (tail : List ℕ) := [0] ++ tail
private theorem ok_root_11_2 (tail : List ℕ) : run_root_11 T4_2 (feed_root_11_2 tail) = some tail := by rfl

private noncomputable def run_root_11_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_11.v).add T4_3.v).add v.v) T1_11 T2_4 T3_11 T4_3 v

private def feed_root_11_3_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_3_0 (tail : List ℕ) : run_root_11_3 T5_0 (feed_root_11_3_0 tail) = some tail := by rfl

private def feed_root_11_3_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_3_1 (tail : List ℕ) : run_root_11_3 T5_1 (feed_root_11_3_1 tail) = some tail := by rfl

private def feed_root_11_3_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_3_2 (tail : List ℕ) : run_root_11_3 T5_2 (feed_root_11_3_2 tail) = some tail := by rfl

private def feed_root_11_3_3 (tail : List ℕ) := [7830020343073642] ++ tail
private theorem ok_root_11_3_3 (tail : List ℕ) : run_root_11_3 T5_3 (feed_root_11_3_3 tail) = some tail := by rfl

private def feed_root_11_3_4 (tail : List ℕ) := [0, 4511716165733702, 0, 17, 842179851478756846, 21, 5434450995343014, 5636512416435918, 356881085149450238, 21, 21, 21, 21, 0, 6705408900427262, 21, 21, 21, 21, 21, 21, 21] ++ tail
private theorem ok_root_11_3_4 (tail : List ℕ) : run_root_11_3 T5_4 (feed_root_11_3_4 tail) = some tail := by rfl

private def feed_root_11_3_5 (tail : List ℕ) := [0, 1756411575191022426, 0, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1031331996437417542, 2476987574626429794, 0, 536646907030949886, 17, 329727555099553790, 2739, 17, 17, 852091737888690174, 17, 17, 17, 5363009444892278, 2747, 17, 17, 17, 17, 303546429976711166, 1280005706092548094, 105695867076505598, 2739, 1703220032267964414, 618815334746238974, 1595406148740247550, 6141815038103198, 175973067706093566, 6414485578984966, 2747, 131881389181562878, 959589592836669438, 6017991361834982, 2747, 0, 17, 17, 2739, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3440828528535858254, 4139607612967274338, 2739, 4607938311584376274, 3440756901476031998, 17, 3643418730373754398, 4463628608726845546, 2504009275227003466, 4102787579969344994, 2747, 4409032655571563462, 2657130601692716038, 17, 2747, 4129808203187165010, 1720381236279136214, 3179547995510000670, 4854462706109558, 1459174325716359658, 0, 21, 17, 5539094455577774, 707071879838464682, 17, 17, 17, 17, 21, 17, 21, 76568035522320810, 17, 21, 17, 21, 5161651870149878, 21, 2747, 21, 175646693469429614, 21, 4747282405793550, 21, 21, 21, 5781716772366890, 21, 21, 21, 5169692548381822, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1765418885570746578, 3413736734666085578, 2747, 3589377378187891366, 17, 17, 2747, 3463275433292322394, 1022324999215355762, 2837276008682230646, 806152484035261850, 2945362666446385430, 17, 17, 1423144365533632770, 2954368701681177946, 319762276841274966, 0, 17, 17, 17, 17, 17, 17, 17, 0, 17, 3913636069931452266, 4174843950276966794, 3053448808017130786, 17, 1680486087102823982, 4881229017934378, 0, 21, 4512170649647114, 5782128737020290, 130613012325881330, 21, 977288500514396418, 21, 5773929540408490, 0, 2107746195915870582, 14737849671643046, 0, 249029931921412094, 2072812081037790462, 0, 1051795882356256766, 7514237082083302, 827090924873228286, 1353421712126275582, 6924950364974678, 6573930371846134, 7144827172081110, 2747, 726700290604273662, 6836422708932446, 2747, 1017038284095757982, 1, 1, 7796883049881558, 7699212633152982, 8117863697309398, 1, 421854403886149630, 0, 2794311198866721738, 9, 2893804210766994378, 3798675591500826442, 2920041715008261382, 3037363986558135710, 3771371792910977266, 2073164191046331394, 13, 2747, 3699209852642428354, 2378901940524142062, 9, 2747, 3698830671455324210, 2516526432285703082, 9, 2678122974775807174, 1903434505211071418, 1723875898513857410, 13, 9, 2047425847905144182, 9, 0, 1141021810077675518, 2194605787205681138, 6195780304325710, 600025481851493290, 0, 21, 6441749071252718, 21, 2747, 21, 5869341466300246, 21, 6194702837845646, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7339173419044126, 21, 7585430041037926, 1, 6907632109416206, 21, 7171420821458534, 21, 21, 21, 21, 21, 21, 21, 21, 0, 1041479400629635722, 13, 2747, 3208018684247811070, 1261015682724527806, 3270421517769758762, 2747, 3536037387869435602, 68635911322253498, 13, 78096110054868722, 2550431566659486334, 491128695767956494, 2792600410592900834, 2775, 2909606297915618538, 13, 13, 908394513302571522, 13, 1245090484878495158, 9, 709619946964766398, 2974543084763023362, 13, 13, 115576261674846338, 13, 6319430765149542, 2469744248341129202, 6732710440012802, 2505931718631728794, 6151022542654990, 1031807193554222734, 151666038143549438, 2047426384775900182, 21, 7251281216924734, 583959417492204354, 7206750627417550, 1335725053717318726, 0, 3415359406830004266, 9, 2784653853234029970, 3036801457513011282, 2461687009952188266, 0, 2911764170568280394, 6661882596207178, 0, 21, 6108402936944890, 21, 0, 21, 13, 6293053420340690, 1902001181835882742, 21, 2117324195468670410, 5425852195592410, 2108299601948701670, 21, 21, 1343818556734025734, 21, 21, 1505160188452139750, 13, 13, 7295884746286898, 13, 21, 1748940142119974498, 6670739212749226, 1677129062427358330, 21, 21, 13, 21, 21, 844068685289927342, 21, 5755983590406722, 21, 6688550786446858, 21, 6406615997028338, 21, 7172669295102458, 21, 7419011854207146, 21, 7286528576502530, 21, 21, 21, 21, 0, 1740135477131367110, 2181073956105090570, 835386941753946142, 1678360222989444338, 2083305025445140346, 683416841572880854, 1124381734695982370, 0, 0] ++ tail
private theorem ok_root_11_3_5 (tail : List ℕ) : run_root_11_3 T5_5 (feed_root_11_3_5 tail) = some tail := by rfl

private def feed_root_11_3_6 (tail : List ℕ) := [0] ++ tail
private theorem ok_root_11_3_6 (tail : List ℕ) : run_root_11_3 T5_6 (feed_root_11_3_6 tail) = some tail := by rfl

private def feed_root_11_3_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_3_7 (tail : List ℕ) : run_root_11_3 T5_7 (feed_root_11_3_7 tail) = some tail := by rfl

private def feed_root_11_3_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_3_8 (tail : List ℕ) : run_root_11_3 T5_8 (feed_root_11_3_8 tail) = some tail := by rfl

private def feed_root_11_3_9 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_3_9 (tail : List ℕ) : run_root_11_3 T5_9 (feed_root_11_3_9 tail) = some tail := by rfl

private def feed_root_11_3_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_3_10 (tail : List ℕ) : run_root_11_3 T5_10 (feed_root_11_3_10 tail) = some tail := by rfl

private def feed_root_11_3_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_3_11 (tail : List ℕ) : run_root_11_3 T5_11 (feed_root_11_3_11 tail) = some tail := by rfl

private def feed_root_11_3 (tail : List ℕ) := (feed_root_11_3_0 (feed_root_11_3_1 (feed_root_11_3_2 (feed_root_11_3_3 (feed_root_11_3_4 (feed_root_11_3_5 (feed_root_11_3_6 (feed_root_11_3_7 (feed_root_11_3_8 (feed_root_11_3_9 (feed_root_11_3_10 (feed_root_11_3_11 tail))))))))))))
private theorem ok_root_11_3 (tail : List ℕ) : run_root_11 T4_3 (feed_root_11_3 tail) = some tail := by
  have h12 : allH [] run_root_11_3 tail = some tail := rfl
  have h11 := prepend (f := run_root_11_3) (ok_root_11_3_11 _) h12
  have h10 := prepend (f := run_root_11_3) (ok_root_11_3_10 _) h11
  have h9 := prepend (f := run_root_11_3) (ok_root_11_3_9 _) h10
  have h8 := prepend (f := run_root_11_3) (ok_root_11_3_8 _) h9
  have h7 := prepend (f := run_root_11_3) (ok_root_11_3_7 _) h8
  have h6 := prepend (f := run_root_11_3) (ok_root_11_3_6 _) h7
  have h5 := prepend (f := run_root_11_3) (ok_root_11_3_5 _) h6
  have h4 := prepend (f := run_root_11_3) (ok_root_11_3_4 _) h5
  have h3 := prepend (f := run_root_11_3) (ok_root_11_3_3 _) h4
  have h2 := prepend (f := run_root_11_3) (ok_root_11_3_2 _) h3
  have h1 := prepend (f := run_root_11_3) (ok_root_11_3_1 _) h2
  have h0 := prepend (f := run_root_11_3) (ok_root_11_3_0 _) h1
  exact h0

private noncomputable def run_root_11_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_11.v).add T4_4.v).add v.v) T1_11 T2_4 T3_11 T4_4 v

private def feed_root_11_4_0 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_4_0 (tail : List ℕ) : run_root_11_4 T5_0 (feed_root_11_4_0 tail) = some tail := by rfl

private def feed_root_11_4_1 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_4_1 (tail : List ℕ) : run_root_11_4 T5_1 (feed_root_11_4_1 tail) = some tail := by rfl

private def feed_root_11_4_2 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_4_2 (tail : List ℕ) : run_root_11_4 T5_2 (feed_root_11_4_2 tail) = some tail := by rfl

private def feed_root_11_4_3 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_4_3 (tail : List ℕ) : run_root_11_4 T5_3 (feed_root_11_4_3 tail) = some tail := by rfl

private def feed_root_11_4_4 (tail : List ℕ) := [0, 0, 995460233937284558, 13, 86050232414227502, 5913289243619094, 519833511172595150, 609455893064273918, 898125447346532350, 6212587890781154, 6441132076026794, 6062212580093342, 6308039831219678, 0, 1497570425126534630, 2623311605729110842, 1676777737984797638, 0, 21, 0, 7021871070264870, 43516646815440502, 52083207563481086, 340779248837697534, 6898768613567442, 7171327535557562, 6871761842760950, 7170494345833774, 21, 7628852898479106, 21, 7663367214091526, 1345790068593269782, 935829537787489510, 1745347572858142718, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7940229761116762, 7820781826870218, 1516837870468459058] ++ tail
private theorem ok_root_11_4_4 (tail : List ℕ) : run_root_11_4 T5_4 (feed_root_11_4_4 tail) = some tail := by rfl

private def feed_root_11_4_5 (tail : List ℕ) := [0, 0, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 896547600967347662, 17, 1005153219210169414, 2242799103780276514, 17, 17, 1040802860811783838, 17, 17, 17, 797943844864928546, 1837475283480389666, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3386713897815270818, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 0, 17, 2234100077362399106, 9, 1104319800712056086, 2314855916268571250, 2297237737291303106, 1846799408581232306, 1936553856857729346, 0, 17, 17, 17, 17, 17, 17, 17, 3571361809369867150, 4409031717242298582, 3841578341607637094, 4211392427847753734, 3463274455917848242, 4219879673673163782, 3643418733468574898, 4481088735813485014, 3080469475932807966, 3913635724123734190, 3242599539712172126, 3779002840390246406, 17, 17, 3134512130320671826, 3940656840893669846, 2819259013511212018, 17, 3332668774563384186, 4021720234026510466, 1504209357395929418, 2558051858537612994, 1828468402212243410, 2963375782424405186, 17, 17, 2296841612072413706, 3215576450718189378, 0, 104851065204494286, 2739, 348538266809515478, 2739, 699202361484193790, 2739, 483284649315561470, 2739, 5692940468735390, 2739, 195231333324704830, 2739, 32251880086638574, 1423143258274311430, 230872277617520230, 2751, 6968562305138558, 2739, 7311747639918222, 2739, 474981553258573822, 2739, 277139829371691006, 2739, 6678420127018334, 2739, 6951210889215142, 2739, 6317067357441870, 2747, 6598619844529814, 2751, 0, 2739, 4598182990544847798, 2739, 4607559754966139414, 2739, 4373002077059798698, 2739, 4607277296216040746, 2739, 3922642973978764078, 2739, 4201866464768802990, 2751, 17, 2751, 3976685456693769346, 2739, 4608307782395798602, 2739, 4608699312134062742, 2739, 4607963690898671418, 2739, 2739, 2739, 4526469465871253886, 2739, 4346941147816329222, 2747, 2763, 2739, 2739, 0, 529069563464801326, 2739, 9, 1794388446652102370, 528716740491980454, 2743, 646162569661119742, 2743, 357686598689835770, 2751, 1433810188213691914, 375348371794898182, 2751, 1460347021609773274, 268767022815386846, 2739, 5, 1651267156060411970, 7310974755684350, 2743, 133711175182458478, 2743, 7215282842606546, 2751, 7479423515441874, 907988865468340010, 6880258214170054, 2751, 7153177783401686, 2751, 0, 2739, 4607946981004640342, 3806706840595984390, 4230211943402045446, 2743, 4607629294916043678, 2743, 4607990184164778470, 2759, 3977311014871138310, 3000346805609488390, 3707653546328383494, 2743, 4246901666591171166, 2743, 4400244283000004614, 2739, 4609112909376549046, 3029114237705262054, 4303255120311332870, 2739, 2739, 2743, 2743, 2739, 3924240216639422470, 2623447937438486678, 3645421505695981574, 2739, 2739, 2743, 2743, 0, 1163041838167781374, 2215872393626402814, 1032652876236959742, 2162022497844531182, 17, 13, 2450807027265400470, 17, 17, 482795976502341630, 1648322307760979542, 17, 13, 17, 1910837579434315774, 826305699043282942, 1830062885806526462, 2235307145931837406, 402378133445316606, 1261760716167016446, 249493180798455806, 2751, 1775188132945395710, 13, 1712357426074685430, 0, 17, 17, 3634410128489479042, 4580166826787674058, 17, 17, 17, 17, 17, 17, 3008410188751583754, 17, 17, 17, 17, 17, 3976727507296886782, 4607786841191635346, 2743, 2743, 3850977908708982758, 4607742087548934986, 3725369700875615894, 4608032225860246146, 2954366949367692550, 4282929637295249570, 2751, 2751, 3197560508689251950, 17, 3305752083864149590, 4589173359815539186, 0, 852746360244269054, 2099271170684972870, 699914441853423470, 2018531996579114550, 13, 13, 13, 13, 465094011252854558, 1504268598425497086, 555500616111984062, 1576960043736378322, 13, 13, 13, 13, 664457587744616446, 2743, 430604744924094462, 1551666388161617918, 13, 2190570217097342798, 13, 2136817292948582126, 42591481081999358, 2751, 6853187253522206, 2751, 13, 1676623298465189718, 13, 1577816785911230190, 0, 2743, 4607478773257856642, 2743, 4607795630485136634, 3724859528453528654, 4607469096495626474, 3824123438535977826, 4607741913094764458, 2743, 4111792741232678306, 3260611888994379626, 4391016098820068262, 3260610904671615802, 17, 3386711634485762642, 4345979165992228522, 2743, 2743, 2743, 2743, 3698730733551676814, 4608318064892488074, 2743, 2743, 2743, 2743, 2743, 2743, 3297131913112968494, 4607522001668012210, 2755, 2743, 0, 5781055917419522, 599179114958227866, 51072276453239594, 833938179066398746, 5353766860213742, 995301500134767554, 113752556725128438, 905405498569624290, 21, 356319038154844258, 590937347594872626, 21, 508912869563538138, 21, 662457606864857506, 6572935747398658, 2747, 6775349125221218, 2747, 6229329799359886, 2747, 6449301003496702, 2751, 21, 6036872482744634, 21, 6309706270099474, 21, 5442380332043178, 21, 5719543446440618, 0, 2287835941134415210, 17, 2323865047915045686, 3643446465288753158, 17, 17, 2440957589793658594, 3499303948101374950, 1783432869158630458, 17, 1765418793316749774, 3098836228614778886, 17, 17, 2008612128964294138, 17, 2747, 3751683179177611270, 2747, 3473268899760717830, 2747, 2775, 2751, 2751, 508915433533051526, 2927893531692568582, 888062132865138942, 2856438246981386246, 2775, 3062455196186268574, 968452526099542714, 3242599422235316494, 0, 1014517768333911738, 9, 1068054312340842842, 9, 833990423048980586, 6986610127268522, 339936941964289970, 601453776880752194, 6669332328770646, 2751, 9, 2751, 168720939747911370, 6581491607587666, 213237141900159322, 429718019197593602, 0, 2396072627059130454, 3441461704052490246, 2459914687175573510, 1, 2495001000531617050, 3688455356107846102, 2585108581731345014, 3760777099484135430, 1892003565709975622, 1, 2026626751264887834, 3296642257565085942, 2098966129760076334, 3270069415276666886, 2751, 3289153289980968966, 2010667936918679558, 3172429041254465542, 2751, 2751, 2751, 2759, 1244501752210628614, 2820840329838854150, 1605282148730265606, 1, 2751, 3198152811748528134, 1568443316861805126, 3090677732085317638, 0, 17, 17, 221481954395811526, 1261013135170755790, 17, 17, 21, 17, 5868015726374750, 482119037614350334, 6114340866608854, 203045205940629502, 1207277209374998526, 13, 1103870108267536382, 21, 4728947694091902, 21, 50116830914780534, 589976266438721470, 13, 364831169306165246, 0, 17, 17, 17, 17, 17, 17, 17, 17, 5, 17, 17, 17, 2305848887131847522, 3598382606304622498, 2751, 2751, 17, 17, 2639114293307260046, 3823561763182172354, 1783431494043933242, 3107490324725700290, 1738395429516204378, 3242598331045369186, 17, 5, 2134711453305609042, 3314655194746066922, 0, 338905630123666854, 1189131540654713850, 1288686086551816802, 13, 13, 13, 13, 950617012977081010, 13, 13, 6351942903074350, 482902062353771958, 6580830425722222, 699554622378789826, 13, 1050108379452665686, 13, 906213094154972886, 6273035713793246, 320808042392857562, 519331747325004386, 13, 518428769106804350, 13, 690014525057723598, 0, 2621100887744165906, 3607389737946830098, 2693158653991622274, 3796541111560024894, 17, 17, 2846280186246592802, 3769518731868739090, 2233791491849197378, 17, 2269820469642507690, 3386713657415439006, 17, 17, 2458970901978765386, 17, 2751, 2751, 2751, 2755, 2711171638681549838, 4057748832421418914, 2755, 2755, 2751, 3422742428186702686, 1747790001408525770, 3688455090130595934, 2134711316281801370, 3463273931203221178, 2143718481688344930, 3652425176009381122, 0, 3796541703719470610, 4345980832832603070, 17, 4481087919434122810, 17, 3715477220318970366, 17, 4589176031648531666, 21, 4608043200913711838, 21, 4607391438600013810, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 4607391516601906046, 21, 21, 21, 17, 21, 4607540483323139210, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608130542505698262, 21, 21, 21, 4608015488783701514, 21, 4608235460101104890, 21, 21, 3580370093746442710, 3806385240615141382, 3796541591296226794, 4607233213125038774, 4607998884821750094, 0, 3378181027444918082, 4589174775801717558, 3913835067836402162, 4607346253697738378, 4608014984492565634, 3742497444318455082, 2911156952316778586, 0, 3451617292486750214, 21, 4265804901848109198, 21, 3753226096947228678, 21, 2901896499871940614, 1, 3234234253627105494, 3986634491499208710, 9, 3707873199713460230, 5, 3961236515371618310, 3281306406740825258, 4609428916401868958, 3101356124712997822, 21, 2632789250705199182, 3465550130932965382, 2956502534086201606, 3996525959742611462, 2848838441108508830, 3708629869627867142, 4609357368030146966, 0, 763290807474105790, 2001112124622031754, 2001552646532192570, 13, 13, 13, 2181360855379479718, 1622467159267265002, 13, 13, 1802628130957904594, 250812895942868838, 1588144447558786398, 1759440357373778522, 13, 2047088348443684542, 13, 1867445741379911366, 142216653613956518, 1114607179392760706, 1236530391708842346, 13, 1397936684160167590, 13, 1389308369907608718, 0, 4607416670281639370, 21, 4446009317133152894, 21, 4085411382188100122, 4608014837051278898, 4607802645898266554, 21, 3463274242230305986, 4607329979534663974, 3405317464045388382, 4337686134636429318, 3535330525725096130, 4607214504742483130, 3742496469964924458, 4607514018841469630, 2743, 21, 3646141149736867202, 21, 2755, 2743, 4600576560339679674, 21, 2755, 2743, 3298625459889468078, 4464741463126188038, 2755, 2743, 2755, 2755, 3969897009661515914, 0, 4113416721996697646, 21, 4608261048218240034, 21, 4275563213573525830, 21, 3598945138188968846, 4607796035218505854, 3326562013433304114, 21, 4150648864824628858, 21, 3592335440193000610, 21, 3172991507380572390, 4005761552682835974, 3672343981792605242, 4608838363214750030, 3501656836078195102, 21, 0, 808434044786128746, 0, 2621727077759525094, 3518207319528054790, 2182147641336131590, 1, 2217516216494399710, 3433391211352506374, 2344048212010889222, 3289592717035274246, 1758043372537970894, 3010017576284725254, 0, 13, 871052460349204986, 13, 1032758644764191942, 1132190251517422306, 825461558596766538, 0, 2792238198484108322, 4030728627526078638, 3806147089745387526, 2918337952460502946, 3949662897620489298, 3008410301942891882, 4165836032223384046, 9, 3571361568869568558, 2494999884016711378, 3517317531204776918, 2755, 2755, 2505543436398355070, 3779930463072681990, 2755, 2755, 2755, 4607760481387307254, 1901484555691762686, 3464058193035689990, 9, 3288958939053752326, 2179985065687324522, 3913634160957788798, 2243581441007535442, 4004023268409495558, 4608670259608101070, 0, 4607708486504022390, 4607689992090002546, 4608217835173388990, 4327965884945285766, 4608759747965313350, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 3726151175827939334, 4608165324585001230, 21, 4491770963798663174, 0, 17, 13, 4508265961701075570, 2928474460495998486, 4499337925966953838, 13, 3359993191120703166, 13, 1729782486620553038, 3296640104754903994, 13, 3923035504571071042, 0, 17, 4607803789669456346, 4608335614611040370, 21, 4608721749258750442, 17, 4607610091874924258, 0, 13, 4580824933300947162, 3833891500754585962, 4608189888131639058, 13, 13, 13, 4165834567811205058, 3334704425017961178, 0, 13, 4608040336046028962, 13, 21, 13, 13, 13, 13, 13, 4607266306066601906, 13, 4607495382685218298, 13, 13, 13, 13, 13, 4608827637424113986, 3663581546471697194, 21, 13, 13, 13, 21, 13, 4608145914839849058, 2755, 4608493430750942582, 13, 13, 13, 13, 3591603118126115290, 0, 4086022710858213578, 21, 4608467060418520474, 21, 13, 21, 13, 21, 13, 4607707000244978678, 3824106904601371754, 4607909929085862318, 13, 13, 13, 13, 3997138190343686666, 21, 4610129349578987402, 21, 13, 21, 13, 21, 3726104176801736938, 4608652493883548882, 4104653369510925674, 21, 13, 13, 13, 21, 13, 13, 13, 3969843913386256626, 13, 0, 13, 3994698090492319474, 13, 4156827900659078442, 13, 13, 13, 13, 13, 17, 13, 4607327801391716162, 3072286184474290626, 4607636077265892666, 13, 13, 13, 13, 13, 3949661948273866322, 13, 4201863742507135998, 13, 13, 13, 13, 3118417294462404938, 4563606581574608322, 13, 13, 13, 13, 0, 4607944146536744658, 4608287366181135666, 13, 4608554753480795978, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 17, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4609083257569486218, 21, 4473956799928207562, 21, 4609231914810091418, 21, 4608243299381019962, 4608441979719598950, 4608687614074528662, 21, 4572543410739603434, 4608809831437641330, 21, 0, 5870047094884514, 328771559906349654, 6037139081119490, 1379033244500811782, 5451399528680178, 1306050956030048058, 194751688558283234, 1891518504653960182, 21, 5844479205921190, 0, 2513764581767458822, 2802728864959946758, 2972383246571950878, 3535675981836210182, 0, 2271646886968639494, 1068964355781224378, 2811026507201261718, 0, 3590673192864079878, 0, 13, 2882308519359395962, 0, 4120825830559446106, 0, 13, 3571965840955225562, 4229939987655631542, 13, 0, 4607715654554481102, 4608379910152548430, 4608422880973264066, 0, 0, 7795738130186046, 1016532269176724942, 251135322400759254, 1291339721795967906, 322651191874838526, 2751, 151848666490396670, 1043596851208601598, 7373560163999062, 2747, 7593540008344766, 2747, 7082696364060382, 2747, 7320234034724438, 2751, 5, 1237679284416421046, 5, 1098093482607820798, 170448356974272446, 1246782613763399206, 7888346039197030, 314485620913216782, 8081920416234726, 701759863037893458, 7654742709665454, 197101007703375870, 7857078836772422, 224465670727802614, 0, 2739, 4168270206064502210, 2739, 4447915956479890366, 2763, 4077801388604500010, 2739, 2739, 2747, 3852649157380039654, 2739, 3789976995217056350, 2747, 2763, 2739, 2739, 2471675008615717490, 3574604098240730946, 2435610795938158874, 3809262222127928810, 2732724833879514422, 3565191535678318802, 2687961448432278498, 3826787505366988810, 1769157971457087962, 13, 1895223199394699338, 3381200561788818530, 1895038247873486374, 3425404295952566282, 2751, 3709571186365044402, 0, 1498558081380915738, 134120270095982414, 1318435356399377710, 5, 1534643511989639978, 7822384639998998, 764436424601639354, 1088739603998840930, 7549052896583094, 2751, 7786727972601086, 737414208622172946, 1444897042982771806, 5, 8063873110547910, 683788869660843166, 5, 1008004131203324666, 0, 2660390581557008138, 4304117411235238494, 5, 3916895521368707606, 2739, 2739, 2743, 4610299780088959846, 2739, 3718253653254615302, 2237061357004395650, 3628436739250810886, 2739, 2739, 2751, 2759, 5, 3539001972742952242, 2615842179356039706, 4223671942697227954, 5, 3863339829664159162, 2003274208922048306, 3354398866886644518, 5, 3210257041956278966, 2751, 4205693407164642370, 2156431286804158474, 3764269915192693646, 0, 1686660820326117374, 1, 1605947746560520190, 1, 213948584882376702, 1024209523337949182, 79104427584606206, 2751, 1, 1488114674827595774, 1462681849150709758, 872028772731645950, 7662920503656422, 737290125705175038, 1335801974294818814, 0, 3451623495042207686, 4050532709962238426, 2751, 2763, 3572991149162180606, 9, 3672404240655388670, 4401821375047289578, 2751, 4085945883549436258, 2751, 2751, 3054395486778023934, 4121819950077025034, 3135736970847748094, 4572223566861605570, 2948338093424782886, 3111087641358647030, 3826390873727863194, 3362720897534955414, 9, 2380594346616123278, 3492579289564621218, 2751, 2763, 2794431960496771070, 9, 2830838684941660158, 3843815281170737810, 0, 530053655371210750, 1498301091837280254, 341258803301572606, 1444693462220807982, 1993256515717918718, 13, 1921577076697157630, 7310768119844774, 2751, 7566035381903078, 322984851747799038, 520430231507103742, 1398341603757600766, 13, 1263585364570230782, 458572561585070078, 1373058423339368446, 5, 1562121904758726046, 1867890663363727358, 1, 1814243232184786942, 7882874574004070, 557607918732918782, 8098499296313054, 746944027470863926, 1, 1255062516503228414, 278071832610725886, 1142872688265322494, 0, 2743, 2743, 2743, 2743, 3762898231321620358, 4609241890194549314, 2755, 2743, 2751, 2751, 2751, 2743, 2751, 2755, 2755, 2743, 3120534637219159518, 4160061900791507186, 2940267688003378010, 4610989357581760450, 3538901907899731966, 4159682826978716282, 3755769358283137022, 4556421686392809970, 2751, 2763, 2767, 2767, 2767, 2763, 2755, 2755, 0, 7136082916600846, 2747, 7320869748657042, 2747, 6862931586878806, 2747, 7047692657528038, 2751, 21, 6899060860152266, 21, 7136667300604138, 21, 2775, 21, 2751, 21, 7840542843640738, 7734440470772674, 8108914185083594, 21, 7444065714105774, 7505303953296614, 7734362888772846, 21, 7523729103080010, 21, 7734921469516178, 21, 7162573843205106, 21, 7382510779845458, 0, 2747, 2747, 2747, 3190751954772500734, 2747, 2747, 2747, 2747, 2747, 2577805008672596222, 2747, 2605187143640809478, 2747, 2747, 2747, 2747, 926782746381482114, 13, 1044175378639230698, 2831510719156851486, 2747, 2747, 2747, 2747, 2747, 13, 377422757820454258, 2308943629312647638, 2747, 2747, 2747, 2747, 0, 7505716701854466, 7691152140826850, 7699402697718354, 287112387234895730, 7241301344013414, 2751, 7426174050229194, 7558553909205570, 7320990150462002, 7391934629771226, 7664875766093450, 7065448203389810, 2751, 7215119340915434, 7206701532006642, 7906067514637138, 224431281608333730, 620704034000476282, 7681294679751806, 8029143988280326, 7857336941591554, 170369991625939658, 21, 7968164193818802, 7813803178367490, 8223470169266098, 7435047075515282, 7611303926430354, 7584683853306666, 7857766555851178, 0, 2751, 3146032549580709894, 1633597183905239534, 3056171448827645958, 2751, 2751, 2751, 2759, 781968271054115262, 2614484373757149190, 1106491327115784350, 2632683344375521286, 2751, 2759, 2759, 2759, 1381883443402511818, 2849731826321756646, 1625033679807976690, 2876920550238998758, 2751, 2771, 2767, 3417414077696422070, 629835443520902150, 2381212329977032878, 936176932444181214, 2453379798178476038, 2771, 2771, 2771, 2759, 0, 6580898281598670, 222181813742194686, 6783208596999790, 2751, 1, 960551635764842494, 114605008168898558, 861709741266219006, 21, 5947717006855678, 21, 6211591500844366, 21, 266685058188075006, 21, 104753186533826558, 21, 79105036543356926, 7302486999600686, 7372846801457030, 781261305031282686, 7099519730479062, 682454624952692734, 21, 6792527992688078, 21, 7030005600922942, 21, 78435923866071038, 21, 6642079826816958, 0, 2751, 2763, 2751, 2751, 2387150224691822590, 3977001040443603634, 2396332908215017470, 4355267915700763130, 2775, 2775, 2751, 2775, 1711628285894458822, 3260928880910793066, 1594481498637991406, 3459060678940162186, 2763, 2763, 2751, 2763, 2091360254400962558, 3482920569541810850, 2775, 2763, 2775, 2775, 2775, 2771, 1181140549147181054, 3252687241322732146, 2775, 2775, 0, 6994392289660398, 6703906656169678, 7188043909016918, 7091167020748150, 6738493910740966, 708859878598586366, 13, 465982055501393918, 6818650834898110, 6484347962002550, 6977092295642174, 6766003586984818, 6562932852928078, 5946605281415054, 13, 15279414873173622, 7478451964636622, 7707150227750574, 7663264558095710, 8045954750365102, 7301838631612286, 556679162339422206, 7504221944647430, 358916543206273022, 7232290276478126, 7276339410717838, 7381909874412622, 7531546610330562, 7038217926512134, 6923537921077022, 7205412538994094, 7213886576635478, 0, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 2751, 674373462948585062, 2363325301024406534, 1543567611713821602, 2813657953419139346, 1043623478882615294, 2777193044067699846, 1598115371041169262, 3800446402220457150, 0, 21, 8452055589133342, 8082031951436802, 215687955912596250, 21, 8152442815028702, 7883724688227582, 8398742344727870, 21, 21, 21, 8205649557609002, 21, 7716950680751142, 21, 7914880204970914, 8750843016961598, 224941131769584926, 21, 17, 21, 21, 21, 8372474299841542, 0, 990571900855916954, 13, 1265132796851001418, 13, 648518084545592718, 2777501985360152570, 1044658484236262162, 2913177708727588514, 260865728151205994, 13, 387186420495701786, 13, 8399810550741866, 2273196090924295826, 8813279032187394, 2300662106536576210, 13, 1175438837397224542, 9, 1319492238727715586, 2670352567187732474, 13, 13, 13, 13, 324258731632532426, 13, 567452914533186154, 2157224165739304610, 8187971539057482, 0, 1481199820050798418, 13, 5, 13, 1355230670980389202, 3021809758525986002, 1589294594984515602, 2931543900562658322, 810374960156513810, 13, 1134510816419124554, 13, 369189090404341834, 2363985180806951750, 873407316253218538, 2454233095738700246, 1517474512000522690, 2706654112195286762, 5, 2679447573776832026, 17, 13, 5, 13, 819619172290926890, 2211267172968420746, 17, 2292331863689172106, 0, 25889102760153086, 7716160800902678, 8160526111342454, 593139529751703550, 21, 7443756300750278, 21, 7654837039992142, 7152823638798302, 21, 7399011491024758, 8829389504724902, 21, 21, 8169682998541694, 1, 8010726074781550, 0, 1264595129664319342, 2957161433720097138, 981756801735557118, 3101654939694844114, 1930401140279824358, 1876797500654587902, 3299355119008787018, 7897534984646478, 2569772950037489874, 2775, 2771, 1024861007940079614, 2866552338333321810, 2775, 2775, 1463263901411786246, 1400618092958358934, 9, 1850546144783945542, 135107065416646494, 9, 468373176737889614, 2453730694704441514, 1025877505868681158, 846269910984503294, 2759398522114468362, 0, 7883312505634254, 8459610805829318, 8046109100924278, 197760423477386622, 7759557293125446, 476375690184282110, 7939920321429230, 332691468076990462, 7575535258643638, 7874756805123262, 7716332989553766, 8116744087018518, 7425512051281374, 7654055540625142, 7583876215205278, 7922371013963358, 261048526807506510, 17, 486016620008333310, 423335644278841286, 21, 8389594182122758, 17, 8627149066148990, 21, 8256956859875078, 7913944246074790, 8529644609912462, 0, 2767, 2763, 2767, 2767, 2767, 2763, 2767, 2767, 2771, 2771, 2767, 2767, 2779, 2771, 2767, 2767, 1535725962157685782, 2985559946458388658, 1706713146204363418, 3057943069304403866, 1841969834238680798, 3192135366452021762, 1950056234531159318, 3417843121991260530, 747596216812182426, 2535499467495962498, 999797753431235106, 2580561741083924018, 873696009338494726, 2885961097974155658, 1152919204048346342, 3111827251907180682, 0, 4194596835171239394, 4609420256544416566, 21, 4095481106083014794, 9, 0, 21, 21, 21, 21, 21, 9, 21, 21, 4608917998406116442, 21, 4609155570579129126, 21, 4608732541609649786, 21, 4608943682520401274, 21, 4348738370996405898, 21, 21, 9, 21, 9, 4456613853389530426, 21, 4609982626073715670, 21, 4402306053516388130, 9, 4609673946674062874, 21, 21, 0, 13, 13, 13, 4536280853871874670, 13, 4608593612344328390, 4608769336602755302, 13, 13, 13, 4364823294390087686, 13, 4014056812183494662, 4302445388900507654, 13, 13, 13, 3852806670650737818, 4195318046079836814, 13, 13, 13, 13, 3789598315560739454, 13, 4042055282231484422, 13, 4041808785275994230, 3600693337379504134, 3853000134155952134, 0, 4472970128236352834, 4554338541356905490, 4608245251724964838, 4608513678565724942, 4436808702627551058, 4608050947329357402, 4608354816231740642, 4472460152544424806, 4607761690174157214, 4608271915033137534, 4247305726424249954, 4544525632511407370, 4608060224601404350, 3861514162792982138, 4167899778021582130, 9, 4167644004129548058, 3834237684489966874, 9, 4203647379237200670, 4437887336418550366, 3897023543647754002, 4230333853588616674, 4401620465067644026, 3960496717831402594, 0, 4608513558759424662, 4608689617916199438, 4608795137188282662, 21, 4608288416448353610, 4608513129019683858, 4608530369488020506, 21, 4608095985144795150, 4608452269635137630, 4212284942285840390, 4383553729298481158, 4607804717500445614, 4608236138190475982, 4608095074850845254, 4608407705247461830, 4591458234298262326, 4609349513342542478, 4609745385158468038, 21, 4546087084547089898, 4600113014307030146, 4609366195272344754, 21, 4609200293369585774, 4609173759137136838, 4285257660034703366, 4483266458300137478, 4608759367682217010, 4608891618365322038, 4609040886077973190, 4609058761647931950, 4609243702654624062, 3326536390771394482, 4142281977431061834, 9, 4024734086954797018, 2777361557110031650, 3485267137949483182, 13, 0, 9, 9, 3628057392897582362, 9, 3708769689634735850, 9, 0, 3961684336416843042, 9, 4340369579975123782, 4502046124820685422, 3988353394675975922, 4312885289679734210, 4429688832260220026, 3943626262385214254, 4240538296450802286, 4403473206583238710, 4610088810299023406, 3997202393105663418, 4222224242368382066, 4393827118059062254, 4546659431888642782, 9, 3854376567095350570, 3889969257430648538, 3502770392258831642, 9, 3782451240870396742, 4115123722398597766, 3592415099985307346, 3853940615030703522, 9, 3826505678204617726, 0, 2362799999659546946, 0, 5, 4304239784068387430, 5, 5, 3443885722892021766, 2417187247561381170, 4060729080310771718, 2462267305971684426, 3754589781766754310, 5, 3521022596122415878, 5, 3907684299599516714, 0, 5, 1642834777692183646, 13, 1822986068459642878, 5, 1832152241809661382, 7794991657508366, 791509356351855782, 5, 1165321800414927426, 13, 1043383955195953150, 7864729234448214, 953756612433026702, 1796519294025080606, 5, 1089138717840382978, 107247402838548478, 972272490288062462, 5, 1264901527164689710, 0, 2767, 2743, 3029865001872529274, 21, 2755, 2743, 3746155745754749594, 21, 2755, 2743, 3276942467282244966, 4610123571518713926, 2755, 2743, 2755, 2755, 5, 4358884656418920026, 5, 3462965598667939070, 4610759663083649210, 3201555073301748378, 21, 2767, 2767, 2444669995486025618, 3971452382117630798, 2755, 2755, 2767, 2767, 3272798502027008354, 0, 5, 3363253849610524730, 21, 5, 2678448459077391546, 4150888527334559750, 3128842455252735682, 4609964322730185302, 2957688747207955746, 21, 5, 5, 2760009329061926970, 4611103545045816214, 5, 881468022227736522, 0, 1876861769301889406, 2993244070682177542, 1795603075776385678, 3362257533154713606, 2029878217195655646, 3236323835155263494, 1435385981129125894, 1, 1164808986236162278, 2866667914345914374, 1525299352305053702, 1, 5, 2904038905319870478, 1751107651749549466, 3318413922402349062, 1931207682224559298, 3201249791875026950, 1300906775016378966, 2516430021355835398, 1026169305156293510, 2714478307693105158, 1408904861738603206, 2741508590048882694, 3493718524403445766, 0, 7381764239449254, 250602601459596162, 503042113190238618, 13, 394302951529967310, 7372461524884910, 619782622831041654, 9, 133139755630316042, 9, 13, 267824462540131486, 466247162726394602, 7848145854225614, 197426103982234654, 5, 674737579081341482, 7697899342184054, 53212754571853822, 7882849349369294, 323613978540383662, 7540368515013594, 7804440485223114, 9, 8090622997256594, 7363862581275958, 7504333999623518, 7522381343001766, 7812506752588838, 0, 2755, 2755, 2119755918819201846, 3798956661017894918, 2755, 2755, 2755, 2755, 2759, 2759, 1569789007423836822, 3199713985148198918, 2755, 2755, 2783, 2783, 2767, 2759, 1976295883884467786, 3881372070654832646, 2755, 2755, 2767, 2767, 2767, 2759, 1228777889353176106, 3119687444003205126, 2767, 2767, 2783, 2783, 2309366677688645658, 0, 2282000150681358902, 3546957508122796038, 2623990886299866218, 4384283205131698182, 2651215584284381814, 3925153915725807622, 1795259685063446726, 3109861989440544774, 1992871461065597918, 3636333918117871622, 3424946502648848390, 2129356887576024362, 3602052137070186502, 2336644722459678458, 4610936737626255446, 2408588405374981514, 4115435578030436358, 1616008442634310430, 3056663454821437446, 1616077793941001426, 3691529590398836742, 1949221527585035110, 3461872646915780614, 5, 2426592813228497906, 4007488403145759058, 4070345233055881050, 1071151386332240154, 2481095209312588850, 0, 5, 629982979900316602, 8133554777669254, 342024269112287006, 5, 792199909041249462, 7865969775713286, 8389586418105170, 278676121841572370, 7733504411434310, 8212762598186398, 7896378278386902, 8520858041728174, 810460666287627710, 17, 8072334179769694, 8828797939981814, 17, 0, 1796521196511041762, 3409021608130516106, 1958527732493064106, 3264721659700974542, 2767, 2767, 2156940352206936530, 4170331357479712018, 2767, 2767, 1409203176732628610, 2994708447842275574, 2767, 2767, 2783, 2767, 5, 17, 5, 2049135521279531930, 3548834608290510938, 17, 17, 17, 2643612093441488138, 5, 17, 1391610087814126370, 3148014422170547970, 17, 3157021725062059418, 2102694246229219634, 0, 5, 2255835144084527162, 3809770949566272518, 5, 1688303302858511738, 2985525284079407262, 1733514508078421794, 3683864035251458270, 1967534846418884050, 3503473948857733238, 5, 5, 17, 17, 5, 0, 4609885913488290222, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 3628136456772984838, 0, 4500999146435649542, 21, 4158989500847841286, 1, 4608776806427394766, 21, 4609005728477536598, 21, 3933413609461661702, 1, 1, 4608381128597868734, 4608592526535770270, 4374554794273660934, 1, 4610000609722490950, 21, 4294871773017800710, 21, 4609603793240302446, 21, 4609823884887998990, 21, 3979223906247393286, 4204210330318077958, 3754175840864854022, 1, 4609322490322739526, 4609234752537985302, 4510498574594850822, 21, 21, 4537967966496112646, 1, 4448763783753503558, 4610566741944112634, 4610619278860358818, 3674364670796197894, 0, 4610972843634348326, 21, 4512016874972082182, 21, 4610439627639645234, 21, 4610628881489257190, 21, 4097254640600719366, 4339943081745612806, 3845026562060640262, 4096792596894556166, 4610307901160784390, 4609877012870537646, 4610536754650759294, 21, 4206176616755598166, 17, 4196579173031069098, 21, 4611394330023244782, 21, 4143311343720018102, 4475759430320029774, 17, 4214664155033273318, 4412255276537520870, 4611482565932216718, 4610638089538781534, 4610655338035822694, 4611155926526718110, 21, 0, 2425082895156006910, 4203530032140717718, 2848808245825277222, 0, 3501460754772004342, 4609100375275695042, 3492717438592806222, 4609364232640154346, 13, 13, 3172214197277543894, 4608475724057516930, 3172486876446100758, 4608783587698788978, 13, 4293373009071594502, 13, 4239567308364847954, 3628388376339550054, 4204480663021439874, 3601639457861258902, 4547061814489238370, 4582887639944268878, 3191073020016209742, 4276168649354169234, 3182373684406881894, 4609733805566479146, 4366081685162368126, 13, 4438367806096755714, 3834929437622176490, 934145472177582078, 3072559212409126590, 1767803598305357198, 0, 2766406446184914334, 4526667498057104154, 2784693523879734478, 4608048916736915914, 13, 4103742438005005234, 13, 4076971529189423850, 2279573484276948302, 3733911282961611186, 2297851765895535718, 4058161385446570130, 13, 3788121123103701794, 13, 3851356141610924650, 2659173275513179934, 4365703796760042418, 2755, 2755, 2938273307116416470, 4293548930512739454, 13, 4221764015785950098, 2010206329048915670, 4076853150424759066, 2779, 2779, 2550629488039042486, 3968841157034531846, 13, 3933111427580599050, 13, 3519483949861399226, 3218359990085733518, 2552621802863251286, 4187244108858502438, 485035206670446590, 0, 2497704082046193662, 9, 1812488762210607102, 1794773087652073470, 3325777860893932370, 1714658851604877310, 0, 1164963955095646206, 1, 1115732102467702782, 1, 13, 547706966808498174, 13, 448935509723115518, 1, 13, 1098311843560964094, 494293103828045822, 7856133969776422, 431559248427773950, 13, 0, 2534101988889710590, 3736150604362730282, 2767, 2767, 2974970606571400958, 3925028487058803714, 2957176110760422950, 4249559918206217230, 2779, 2779, 2779, 2779, 2488247595738050270, 3888656350354742358, 2515506688365833718, 4132105439157631994, 2444897003639320574, 9, 2508474915188752382, 3619932525953641138, 3066120120127278990, 3826706042723658618, 1697053184009990142, 3209660903194823378, 1697624655513481214, 2779, 2453045811117322238, 9, 2507379097712365414, 3745526711243475858, 13, 3484211616091466586, 0, 4158627287227247090, 4609259366676736218, 21, 4609416794467052058, 3942102781652318450, 0, 4608190954975262578, 4608407051833742794, 4608397663471408762, 21, 4608181570413197586, 4608370635150178386, 21, 4607689569326823026, 4608103629775770842, 4607935886040692042, 4608261968308351998, 5, 4607908806167230362, 4608199845817669082, 4527869654343956450, 9, 4609127910428485370, 21, 4545786724599806290, 4609004125151189162, 4609013586880149226, 4608512218076100322, 4608706316246226226, 4608758491903186378, 4608855824367973466, 4608406007855208650, 4608617054301878258, 4608740925352752674, 4609093146795767010, 4609126411779004786, 4096606000967240002, 9, 0, 9, 4330582307286402962, 9, 4375406613212383466, 4068951436693448594, 4429441613943252610, 4519382120361870578, 9, 4483229026989717586, 9, 9, 3943616087607920474, 9, 9, 4150613054346725754, 0, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2192861599075942350, 13, 13, 1705685589213515726, 13, 1580037798781059030, 13, 13, 0, 3547033313239428286, 4609619422727023074, 3691509141355154478, 21, 13, 13, 13, 21, 2755, 2755, 2755, 2755, 13, 13, 13, 4438095128265656762, 3656012507162758654, 4610376109544565378, 3818634675187326334, 21, 13, 4601113119201389490, 13, 21, 2755, 2755, 3372373692344278270, 4610309710468798994, 13, 4447603704071744314, 13, 4591965182953212514, 3511268400268585586, 0, 4025334065980177250, 21, 3764231794501622010, 21, 13, 21, 3808831430328371978, 21, 3637421966367799906, 4583094325198628462, 3700917345972131746, 21, 13, 4609434396228151402, 3556146066566335058, 21, 3701708777955793842, 21, 5, 3673991721757346894, 21, 3944753057308769266, 21, 3494516532468259730, 4610565737563596490, 3183478939636996322, 21, 3398942291368815602, 4610208555027204378, 3620115652591483730, 21, 13, 13, 13, 3988324504532109610, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1079342193943523294, 13, 872612018112069590, 13, 13, 13, 13, 13, 13, 13, 97601508301123470, 13, 13, 13, 13, 0, 2755, 2755, 2755, 2755, 13, 13, 13, 4311492961774901498, 2755, 2755, 2783, 2755, 13, 13, 13, 13, 2755, 2755, 2783, 2755, 13, 4249023108355066546, 13, 4411398985758624170, 2783, 2755, 2783, 2755, 13, 3996408113265900042, 13, 2755, 2849204071046736354, 0, 2783, 2783, 3200301026985448858, 4609356886001222006, 13, 4608871360786892634, 13, 4609091830316107082, 2783, 2783, 2452026752320939210, 4185552543333638150, 13, 4545191959990711802, 13, 4608476078597333862, 2783, 2783, 2868165342243329978, 4610526774383432382, 13, 4609966479143864270, 3245899069655222922, 4610059400019420754, 2783, 2783, 2273514253501765042, 4448027932884213766, 13, 2783, 2795081710714816922, 4609645906816574594, 13, 3618791840467634578, 13, 3799058971141294226, 3075039360258571478, 4556732432611691266, 3575044472423431010, 4610731863198906610, 13, 3970661948988639834, 13, 4123845909372692858, 0, 13, 1017026676201013246, 13, 873404078284357630, 13, 13, 13, 13, 287179680129454078, 13, 35479478751281150, 13, 13, 13, 13, 1044655616272252926, 1134903719901544190, 13, 13, 13, 323877409240293374, 13, 288226939003592574, 13, 13, 13, 0, 2767, 2767, 2733680831007882646, 2767, 2975419207973367166, 4493061912390978442, 3029743878704622830, 4610454595936742010, 2779, 2767, 2783, 2767, 2551781776265907518, 2787, 2787, 2787, 2544530298667294230, 3935685748322323002, 2580559366726081630, 4170330351761676578, 3093361620619316910, 4115292385764567890, 3165735874290789902, 4494069511558204130, 1823954272871226942, 3116351772320300070, 1986084199194844198, 3909121616600930282, 2561664186180202102, 4097224935819381578, 2643063231300840886, 4575195516725086858, 2723996084581776066, 0, 2715605581795695354, 4611392750439913026, 2670280014758418634, 4593581186479035434, 3138221696110185566, 4610696780912871674, 3355054185468205994, 4610917113057617738, 2783, 2783, 2219999234642417594, 4611657321335107838, 2787, 2787, 2823286382440184522, 4610741088487384498, 17, 4053237045462833066, 5, 3220069530156416270, 4611453502090099122, 3175034058203921250, 4611629776506492978, 2121192557684841042, 3819049951049487930, 17, 17, 2760666995267173630, 4611488471881836746, 2787724370418932482, 4611682450220463834, 13, 3619381178221799906, 13, 0, 13, 13, 13, 4538370588428609874, 13, 13, 13, 13, 13, 13, 13, 4357918740418078858, 13, 13, 13, 13, 13, 4493682037208459978, 13, 4611013276843051474, 13, 13, 13, 13, 13, 4277267362838841906, 13, 4556829189425809706, 13, 13, 13, 13, 0, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4564609334052915458, 21, 4609794890113673186, 21, 0, 4608608864465577314, 21, 4608811372433343514, 21, 4608555404894680946, 21, 4608722676913043042, 21, 4608182305796019206, 4608424764987618046, 4608415634457457294, 21, 4608119989964773010, 4608345024528528642, 4608313684642895186, 21, 4609339068527486442, 21, 4609532737494484154, 21, 4609180055886546906, 21, 4609356081085990626, 21, 4608996072682898570, 4609014197277049710, 4609224951804338990, 21, 4608828186614322938, 4608881671682520410, 4609021829786375642, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 4608644650946560246, 21, 4410741723624816646, 4608494283940549614, 21, 4608661787866128982, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4609445129301049766, 21, 4609638987204624398, 1, 4609206784210207882, 21, 21, 21, 21, 4492358226111457298, 4609391076488218178, 4591639728505751226, 21, 4610297344307251218, 21, 21, 21, 4610182114697341266, 4610234874708568130, 21, 0, 4610042944418858634, 21, 4610227765803550066, 21, 4609787166231939138, 21, 4609945552034244450, 21, 4609823093792654642, 4609594867803808750, 4610034329259729894, 21, 4609523257822807922, 4609409557111596482, 4609708057699124834, 21, 4223191022325933914, 9, 4565812065449895482, 21, 4267936154824878234, 4574444717787219938, 9, 4259175899009566274, 4384907596266661082, 4610812971908138170, 21, 4330872157449373682, 9, 4610350352399763194, 21, 4610271685703705610, 0, 21, 21, 21, 21, 21, 21, 21, 21, 4610228066988089982, 21, 4610404281212150014, 21, 4609884160241485106, 21, 21, 21, 21, 21, 17, 21, 21, 21, 21, 4610971465193595758, 21, 4611103638877540878, 21, 4610500015165400546, 21, 21, 21, 21, 4610252260086851682, 4610086095939266194, 4610322655309227794, 21, 0, 0, 21, 21, 21, 21, 21, 21, 21, 6661042648189394, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 6609842066514994, 1992433685817442310, 6961935356396078, 2118859664855965702, 2775, 2126296795288957118, 2775, 2775, 21, 1587329312802824198, 7031917537075742, 1785716214629613574, 21, 1433164468207996934, 6336248816641266, 1712919559909134342, 7586250707543530, 13, 7907488885285978, 1822510889544892550, 2775, 2775, 2775, 2775, 21, 13, 7709233342186478, 1453197930715398150, 21, 934492522170085582, 7172023094748746, 1236550107955666950, 0, 9, 7259890122114842, 7480020298712562, 21, 6854668564875530, 7057159302416394, 21, 9, 21, 9, 21, 7726160017393642, 7933053079631610, 21, 7391384488536458, 21, 7585044748159170, 21, 21, 21, 21, 21, 9, 7444281498732554, 0, 223486733282877526, 2227165786615554054, 773101637740937222, 1, 2791, 2791, 520283670991020574, 2425024794020986886, 34352883463708678, 1, 6609142825837342, 1920445645276815366, 313144347562410422, 1, 107294741850993326, 1966757873297285126, 467705857476882830, 2110916853052448774, 2791, 2771, 8056756962636638, 2173729615860244486, 7995355791901246, 1678439278760935430, 80352309335175246, 7444861210641626, 1570018515944169478, 7752999687856902, 1822343085911056390, 0, 21, 21, 21, 6238203168689074, 21, 21, 21, 5744801696759278, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 2775, 2459412195176347106, 2775, 2775, 1171302137674595390, 5, 1022656691621067778, 2810639279212984178, 21, 1901220962951492834, 5565680212015058, 1919253048572506830, 536461716884552338, 5, 2775, 2775, 2775, 2775, 302705672221359806, 2577015442493143354, 2775, 2775, 21, 1370487292208084170, 2775, 2775, 21, 1973638723560011786, 2775, 2775, 0, 21, 6440573647178498, 21, 6643030024989218, 21, 5973508948249926, 13, 6202310672223350, 21, 21, 6643141635623218, 21, 21, 6237791321656098, 21, 7065353538276154, 21, 7258970856622722, 21, 6721575799999782, 21, 6932742379875454, 21, 21, 21, 7135894290844058, 21, 21, 21, 6818607944321866, 0, 2775, 2775, 2791, 2759, 2775, 2775, 2791, 2791, 23839684127036986, 2000449981332172806, 411545265244931274, 2190194927767490566, 284251183399303586, 2369453745407784170, 609003216993409002, 2504561820593812070, 2775, 2771, 2791, 2771, 2775, 2775, 2779, 2779, 2791, 2791, 2791, 2791, 2791, 2775, 2791, 2791, 21, 6934953437586390, 21, 142518060629852166, 21, 6591196930979378, 6968750966810826, 857862778285715810, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 17, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 8285616916686650, 13, 8584830476998130, 13, 7832042433227122, 1552585181450192090, 2795, 1624937445178491726, 21, 13, 21, 13, 21, 872506454029222734, 7796686983915338, 998866728850997694, 13, 13, 13, 13, 8513953903684162, 13, 8786676130888018, 1544585134962783546, 13, 13, 21, 13, 21, 13, 21, 990528032170353622, 7734749444843810, 0, 89922457598899338, 13, 432231179484140414, 1913502074013339758, 8461178611906298, 1742277326614389190, 8857269466994002, 1904574039402975342, 8505528746316782, 13, 17829679696605758, 1643101189699575814, 8056309460272674, 1183734216342913102, 8355591668782250, 1507966761026461702, 17, 13, 17, 13, 117093012814927914, 1661828216421659638, 17, 1823957683209048830, 17, 13, 17, 13, 8557815208433450, 1134810346449465982, 17, 1337569061311762774, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 7132570964774126, 1876183848252671906, 2775, 2775, 6774891339726702, 2379935000418433530, 2775, 2775, 21, 457673909873718522, 2795, 2795, 21, 1569120079533046010, 2795, 2775, 8196757340605558, 1876927040802760866, 8495782006221722, 1787488684780029810, 7896959434379150, 9, 8239844410830526, 2282069909970364826, 21, 908961525340178258, 7985445964728818, 702473576935990602, 21, 1570158344557013394, 7681336284441614, 1399553808243943586, 0, 21, 7549361661045618, 21, 7742953205394146, 21, 7302443974823198, 21, 7513584772320414, 21, 21, 21, 7523085307030010, 21, 21, 21, 7285032475192178, 21, 7958585851038650, 17, 8152160219716410, 21, 7786512214535478, 21, 7993237798227150, 21, 21, 21, 7866278724397650, 21, 21, 21, 7672275043560354, 0, 2779, 2771, 2779, 2771, 2779, 2775, 2779, 2779, 2791, 2791, 2791, 2791, 2779, 2775, 2779, 2779, 8838873002695314, 1832964589253252554, 234186006277159226, 1995094021903103098, 2779, 2779, 2779, 2779, 8240575922063634, 1017813280662881222, 8548559746897922, 1328561475166409358, 2779, 2779, 2779, 2779, 21, 7682526259168610, 21, 8329211314102814, 21, 0, 21, 21, 21, 7656644501901662, 21, 21, 21, 772290810040284618, 21, 21, 21, 21, 5, 21, 21, 21, 21, 21, 8690425177392030, 21, 21, 21, 8188179500291746, 21, 21, 21, 21, 21, 21, 21, 7479001281120618, 0, 21, 449251163631190022, 7699471066228282, 1052742052353302534, 21, 2795, 2799, 2791, 21, 259980966149038086, 21, 845457542101721094, 21, 7154009697644974, 21, 430791493720346630, 21, 198158295215456678, 8161428776519450, 675539684395745422, 21, 76062720490730570, 2795, 2795, 21, 8610952285200694, 21, 405006841682935814, 21, 8135142647296910, 21, 8636679366279374, 0, 2145828708352602118, 2569570972653273094, 1, 0, 3779064080204034750, 4067285806539075662, 4437020866176995334, 3923099322022884442, 3387550049331228678, 3743893300822291198, 4131317484374052870, 4509778053831135238, 3851631417276405194, 4220926569599726598, 4509460694369374926, 3270989072390156582, 3280286465950027782, 3906392289642328070, 3527455807811613494, 5, 3780379511858409646, 0, 3842624709278978054, 4167143435502030854, 3635868110737539078, 1, 4202322516334604910, 4607981146192187694, 4499639377130835974, 4608192312851812358, 3279890191828250630, 1, 3635027370756272590, 3761304194137247750, 3825485877823356934, 4212795393969127430, 3609594442377846790, 3987817624421097478, 4608346123294142870, 4608689428644647294, 4572695618982965254, 4608882968821387350, 3181523762238484486, 3726459295281127430, 3118701984621395974, 3815774213856293062, 4383439156168773638, 3726080470978859014, 4122511784537182214, 3735712518655594502, 1569736902933876742, 1, 1641354313861165334, 2254212840056778758, 1904055068150817126, 2399582385376116742, 13, 0, 3253977230454048002, 3492914533237383950, 3970093646160249446, 9, 3627555500200056234, 9, 2992768787074487006, 3209240954262376454, 3961104313969807366, 3208456980913493378, 3465302974471426982, 3996736612493177542, 3137710601734735106, 9, 9, 2867644501271569150, 9, 3083253530273498482, 3173369537645986826, 0, 3862597117329907718, 4303571373926170646, 3628506419682017286, 4060482393157664774, 3970049042925142998, 4294176429319250646, 4483811441734557926, 4609604454020022494, 3110310987617099782, 3763068887318044678, 3056373165348577286, 3610043128618565638, 3879880602592850070, 4357156661517103238, 3727030791871381510, 4204210127880765446, 3345276673113932582, 13, 3674629213640687694, 4142229166514577478, 3484328872137442706, 9, 3790947618190730190, 4141775441874895582, 3084349876509597702, 13, 3030218394438385670, 3673683127414349830, 3308759095932707750, 3853342798533771982, 3665040690563588310, 4177857225905684654, 3673700164971716766, 1255527565849763846, 1912999742794039302, 1255535982917185862, 0, 2596847665143300102, 1, 2641971493858574342, 3082752213999308806, 3843772641315196934, 3046934403536179206, 3681792494316503046, 1, 2479366535722348550, 2569596781003337734, 2498573736150851590, 3353795595313029126, 2561579927646208006, 1, 2993736194098057334, 3817402181488697486, 3011807579013226502, 3745441263389425670, 2093091200069730310, 1, 2354101765151068166, 3380544157669945350, 2480219971358785542, 1, 3029658901943439366, 0, 7681931123779042, 1831552127677898758, 0, 33884753637288194, 159580055341763378, 60457089233127986, 7338118513748762, 7470257670392226, 7699213996349586, 7152910984621126, 7161587036711866, 7390517584472754, 7303174844606674, 21, 6994650231360146, 7170761254627754, 0, 2783, 2759, 1236302698313753158, 2758273200799408134, 2783, 2783, 1406840190187857226, 3234941530647830534, 727105351524320094, 1, 897625362881480266, 2648967563550789638, 1132120784717202602, 2685590423122911238, 2791, 2791, 638533784325149342, 2605977899363680262, 2783, 2783, 2783, 2783, 52542108750939078, 2074289153337556998, 449061443796714038, 1, 2799, 2791, 1777142082786407054, 2258935235710779398, 1219324580923090506, 0, 9, 3118288071324598278, 1017003613798789342, 1, 1160620624323695590, 3038129429954568198, 1453544240088355286, 3002197587527098374, 908084853786264414, 2587602333061857286, 1, 7346708608747354, 1191952032079978502, 2263949274471759878, 8451614378194826, 1427640204210786462, 2454284383352942598, 0, 7628518239308618, 7949807604529706, 8187517065435466, 7478538015140950, 7733590386469882, 7610599769983994, 7966867441130282, 21, 7699127585679698, 7888432731691130, 21, 7461040410880730, 7417154460027722, 7645913150646810, 17, 17, 17, 7760167434243182, 8222005145648198, 17, 17, 17, 17, 17, 21, 7857061879810850, 17, 17, 0, 2799, 2803, 630300683484009658, 2453898226660159494, 2779, 2779, 2783, 2783, 8284729313817946, 1787066328915804166, 8724933782172446, 2048204644195459078, 2799, 2791, 2799, 2799, 17, 2157223557443490646, 17, 17, 2779, 2779, 927739644844595370, 1499649371963134174, 17, 1616791791599317358, 17, 17, 2799, 2799, 171135071246792554, 2130201431893717406, 909724165056403378, 0, 1134536776019350462, 2570851010914906118, 936571129391224154, 3003266381145452550, 1427243886920602630, 2994100972609523718, 342202738999824662, 1, 350839432976839630, 2462394561408122886, 1, 5, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 8029315872073322, 990377435140456454, 7958131042551898, 0, 7967966928250042, 1471567884283863046, 8311345595335350, 1, 2799, 2791, 7883811725067570, 1822658968147771398, 7822771289326642, 7435038864115258, 1088413804937306118, 7690332005106834, 1, 17, 1143781924143243270, 17, 17, 2799, 2799, 8521725533775450, 1571570455156170758, 17, 972284266829914118, 7888217665455866, 675125388176916486, 17, 1273919360600915974, 8986871003841986, 2057922725206089734, 0, 1, 0, 1, 4121917688386924550, 1, 3843094888558903302, 3572606120465002502, 3461177917929848838, 1, 1, 4167776316355829766, 4374924495646679046, 3888817117124231174, 1, 1, 3546270780745490438, 1, 1, 1, 3529117910203277318, 2686821926590775302, 2786847376501587974, 0, 3466429464166694918, 3862394267093712902, 3362872984067342342, 4285872969766649862, 4510692397027909638, 3979716156643459078, 4231565943297466374, 3020405846843531270, 1, 3547062677688270854, 3979170815775694854, 3425571049840984070, 1, 3530417045949648902, 3971101048480325638, 3417686146519281670, 3799928958470291462, 4232854806115926294, 4502362668205621438, 4151869204050657286, 4403362650308501510, 3003117434792525830, 1, 2994030950802055174, 3611076591848693766, 4087881960811397126, 3475898153261727750, 3898748291824762886, 3673778969937166342, 3557067478114525190, 1, 1, 0, 3029069513215311878, 1, 1, 2624586196287496198, 3002791459677224966, 3610368356347428870, 3002769409692327942, 2579299069040394246, 1, 1, 0, 6448707313728910, 0, 1738798859481513206, 1369970217102343838, 5, 1243930519561830150, 3009324860577937986, 708028913531485542, 5, 105922560049307102, 0, 1693762520029854926, 3143940032960657578, 1711996786853002202, 3333082266917140338, 13, 13, 3463791642014644650, 1207453277663263634, 1103861458732579562, 2783731348588721794, 13, 1244198568915066478, 2775, 2779, 2779, 2108986453931892102, 3414700757671213834, 13, 3572458419996498530, 500933296222371158, 2541038439696955458, 411094211698113654, 2799, 1586344597263277382, 13, 3036415990528211298, 13, 3019452450113559122, 21, 492688551377369314, 6888469539285722, 0, 14646061314341826, 5867492169489066, 2081851688653682098, 13, 21, 7372725914586398, 728282803933732086, 0, 21, 7037663511359342, 13, 7275115320422142, 13, 13, 13, 21, 21, 13, 7029198503996734, 13, 13, 13, 21, 7627409345802054, 7522105895177694, 7873631490666230, 619781980990828542, 13, 13, 21, 21, 21, 7504487843155262, 21, 13, 13, 0, 2779, 2775, 2779, 2779, 1929493379200368310, 3627033889542765654, 2001814856355753406, 3681376041025796930, 2779, 2775, 2779, 2779, 1280737538909789814, 2910821181491772146, 1407102211560045934, 3109137474094365258, 2779, 2779, 2779, 2779, 1768217158957813758, 3299195513730063306, 1858570480859492142, 3592280869373447082, 8062766547570382, 2779, 2779, 2779, 952828063789662206, 2947729698424921094, 1106231849198161630, 3227348106911407002, 13, 2840240850115640026, 21, 7566574072175066, 7557255526959882, 0, 6571771271863266, 2795, 2799, 2799, 546483674476903958, 726900338715065598, 2451559530551572738, 21, 5, 21, 1105503264671003762, 21, 21, 1142473421813184666, 8009919695633082, 2795, 6896212304928686, 2226986804848884426, 250380794910211694, 2371418171488860666, 21, 466775372415891138, 21, 224200963005608958, 21, 5, 21, 1659735477093136490, 13, 2002712057265904130, 0, 3189931524715706114, 0, 5, 4364460108898366498, 4607989341178499766, 4410024015695967658, 4608460068751004678, 4608353880457942042, 4608627186263814926, 5, 4599209547142264578, 4608485856011433274, 3788544997381371106, 4076845690951561982, 4608433749711663446, 4609005374886769038, 4365703282136397850, 2821278230722376326, 2776893590359775186, 0, 4086728349281736314, 4302919153078097130, 4537290519079032010, 4609278268400530310, 4212582178228869210, 4609021811575322482, 4609066560864425362, 4068458881255191730, 4374818494751445846, 4564065860699812390, 4609146413039129030, 5, 4383586735255189066, 4608881851635455074, 3637054773857486674, 3925540176577144378, 4168470991492146386, 9, 4060286846979909618, 3528906870279374378, 9, 2779, 4213463101790323542, 3735719956582799338, 4060163624368633594, 4267215442133742922, 3754368266495161402, 3907506506550466658, 2047609655353406898, 0, 3388433033542497222, 3690358892388151646, 4428949737571045382, 5, 3046441023573061766, 3335260985475241042, 3907042491168420662, 3736459575721234838, 4258516827689406766, 3618511948342941418, 4015030759403181418, 4321188286098256862, 2857941109647077942, 3056389747518492678, 3880223298469343238, 3407000975934747722, 3583539455580590366, 3353730912771634842, 0, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 1703147917725391514, 3616764986061223274, 1748474537591232674, 4094032249467433430, 13, 13, 13, 13, 1180704342374226266, 2954850542637020298, 1370247459668883330, 3225013885970936142, 13, 13, 13, 13, 2783, 2783, 2783, 2783, 13, 3653756310055958842, 13, 2783, 2799, 2799, 862220190818674794, 2326189218180026374, 13, 3234635706559100994, 13, 3441946390937056882, 2020568128376654082, 0, 1874976270944036450, 3905541583951548422, 3545848054238658566, 13, 4301417038611354706, 13, 4607750315791937702, 3198555882379325446, 13, 13, 2783, 2783, 1714289866383213778, 3609883611125096454, 13, 2783, 13, 4609161967778406870, 1141751810791474762, 3118498249991536646, 9, 3046722671965593606, 13, 3815859509679371102, 13, 3996312019794120710, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 7336070344534554, 1885187460447474494, 1052443776962160546, 2975480782961848406, 13, 13, 13, 765018207825038398, 0, 2779, 2779, 2783, 2783, 2056104342756920558, 2787, 13, 2787, 2799, 2799, 2799, 2799, 1479414892563729542, 2799, 13, 2787, 2779, 2779, 2787, 2787, 2787, 2779, 2787, 2787, 2799, 2779, 2799, 2799, 1246133709059886526, 2779, 2787, 2787, 1778407289008769506, 0, 2783, 2783, 1463570463031563754, 3764303499015163910, 2787, 2783, 2183432188451793322, 4610573782877053750, 2799, 2783, 999066606305629370, 3047716707458678790, 13, 2783, 1444529623426312258, 4286063853133332486, 1481681462708459914, 2787, 17, 3494791302691033774, 2120909558188690510, 2787, 2247292286872861282, 4467567185242363114, 1990587560250631202, 2807, 17, 3102978316010467382, 1373092118416313210, 2787, 1508701819919726938, 4143307961144902190, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3799190910863887186, 13, 3862452412164524666, 13, 13, 13, 13, 13, 3452193837625359050, 13, 13, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4006805094944614786, 13, 4295374120807335994, 13, 13, 13, 13, 13, 13, 13, 3979897846955910946, 13, 13, 13, 13, 8185339200277146, 0, 7108290721540546, 2799, 7451489083893770, 2799, 13, 2622871929349994402, 13, 2848333257257096546, 7020686290454642, 1087831897217691926, 7267106070972146, 1560982923571843078, 13, 2001401938930824810, 13, 2154744082998490118, 2799, 2799, 2799, 2799, 439822250656230702, 2811, 530254883365243882, 2799, 7610324717152498, 287990273239797766, 7896292522936242, 1255974274375180294, 7292355454442410, 1759201328006952610, 7617742553967234, 1957939945024672638, 774315678824794274, 0, 421994207710627338, 2398898985036546054, 782458580796630026, 1, 13, 3208999459966562742, 13, 3245310728473460742, 295700110256514362, 1, 13, 2398272723596800006, 2587644810679500806, 8793502935713506, 2292075038999420934, 17, 2525972266447339526, 512755056783575642, 3273716713487376958, 675360019332761546, 3399888791264051206, 8257138830427618, 1796204202979008518, 1, 13, 2327706049495470086, 13, 2597694346533175302, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 3037686750470740514, 13, 13, 13, 13, 13, 13, 13, 2560199637298092386, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 0, 4607742535857484334, 4608174153872691614, 4608033082089959558, 4608354628633120870, 4517660969660315010, 4608059186079233022, 4607900260008498182, 4608217653402104558, 4121353931148226894, 4076643665411944454, 4319494082633134838, 4608653068286227110, 4608803168547164670, 4608925970860134662, 4608979210930700502, 4608449894736942554, 4608644211723875418, 4608678765251679362, 4608793840037598038, 4509274869845717030, 4608644924977975342, 4140437398296481798, 1, 4329002486594532530, 4608424326779835150, 4608344462513296054, 4608600369146597878, 4609418491466166326, 0, 4293199292177330182, 4608111697179693670, 4608362995288134070, 4608305632333983910, 4607742278838972518, 4429063778896314374, 1, 4077994406511370246, 4608898947018216198, 4608943537041433142, 4609092839256367454, 21, 3852523956614217734, 4608608684882800894, 4608767684118835390, 4383719455863107590, 4339501521515094022, 4321089499094595234, 4609267982868526178, 4483456580644111634, 4609514231047394070, 3443187992439156742, 3592061935877521414, 3996874306683171954, 4285368566052885182, 0, 4609542417701253530, 4609445411691520638, 4609867306806796734, 4609603827575390566, 4609250518986159706, 4609207281483084986, 4609461741543187738, 4609356866880685014, 2799, 4609331165729550502, 2799, 4456384777987899398, 4608968941140513986, 4609040181645161334, 4609241792225129294, 4609207385015358062, 4313201588251640986, 4483925309907198814, 4610795500115714726, 4610202090288144918, 4411813736720615162, 4492650424300193114, 4610218393959114170, 4609884752301335642, 4358308073529090534, 4601001445472067910, 4609942365114683534, 4610167034907967518, 4492781669911328130, 4609647274768782326, 4610121602735940606, 4609788046952186622, 4610566406360133798, 0, 4610096263296303142, 4609753507470622782, 4240854128527179782, 1, 4609664275326837686, 21, 4609849311384355382, 21, 3952324522088464390, 1, 1, 4609479557658997166, 4609357064885436750, 4600683842887122950, 1, 4610971619997245726, 4610334126499660030, 4502947042549743622, 21, 4610385683304047738, 4610007983787975526, 4610544271003296542, 21, 4115311881782935558, 4339995072610377734, 3872047279617187846, 1, 4610324119444521606, 4609928887821500910, 4610491554805711102, 4610052196609147086, 4466512611527729158, 4295070655108462306, 4610200393626154154, 0, 4609408436905428562, 21, 4609567041688134914, 21, 13, 13, 13, 21, 4609170865323873562, 4609154101818856398, 4609355901356250014, 4609277444894974638, 13, 13, 13, 4609144932176917714, 4610006716831606474, 21, 4610147669336475042, 21, 13, 21, 13, 21, 4609857106117322154, 4609655564642681930, 4610015693774644306, 4609770060115526470, 13, 4609487910560945698, 13, 4609584788044416322, 4610323402252460926, 0, 3735676458584535046, 4167960853463945222, 3564768543372156934, 1, 4077447591845950358, 4608925858373816774, 4536999420452925638, 4609110671135060134, 3082716197456138246, 1, 1, 5, 3825466126255517710, 1, 3808763495318614022, 4285696764111962118, 3628645967880265734, 4060587134835867654, 4582800718397666046, 4609576949092069958, 4610095145939317070, 4609735322084962614, 3065484891156230150, 3736196011713863686, 3065528923563122694, 3754041884188602878, 4600569801503191046, 3943465842284064774, 4312480240744312838, 3745809479811395590, 0, 1, 4294104550529658886, 1, 3970048134451339270, 1, 3502545281803763718, 1, 1, 4511209777936637958, 4609893772336947222, 4150931016642887686, 1, 1, 3736388564413317126, 1, 1, 1, 3889931406833964242, 4610481782704107966, 4142216549491569526, 4610565251961999542] ++ tail
private theorem ok_root_11_4_5 (tail : List ℕ) : run_root_11_4 T5_5 (feed_root_11_4_5 tail) = some tail := by rfl

private def feed_root_11_4_6 (tail : List ℕ) := [0, 4608531451560022022, 4609022135370449822, 3398945162811777766, 3538991763658686470, 3371650241918846466, 4421801769067164118, 3075121259276808198, 3003133562538573830, 3201089497092920150, 3584554494495748102] ++ tail
private theorem ok_root_11_4_6 (tail : List ℕ) : run_root_11_4 T5_6 (feed_root_11_4_6 tail) = some tail := by rfl

private def feed_root_11_4_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_4_7 (tail : List ℕ) : run_root_11_4 T5_7 (feed_root_11_4_7 tail) = some tail := by rfl

private def feed_root_11_4_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_4_8 (tail : List ℕ) : run_root_11_4 T5_8 (feed_root_11_4_8 tail) = some tail := by rfl

private def feed_root_11_4_9 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_4_9 (tail : List ℕ) : run_root_11_4 T5_9 (feed_root_11_4_9 tail) = some tail := by rfl

private def feed_root_11_4_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_4_10 (tail : List ℕ) : run_root_11_4 T5_10 (feed_root_11_4_10 tail) = some tail := by rfl

private def feed_root_11_4_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_4_11 (tail : List ℕ) : run_root_11_4 T5_11 (feed_root_11_4_11 tail) = some tail := by rfl

private def feed_root_11_4 (tail : List ℕ) := (feed_root_11_4_0 (feed_root_11_4_1 (feed_root_11_4_2 (feed_root_11_4_3 (feed_root_11_4_4 (feed_root_11_4_5 (feed_root_11_4_6 (feed_root_11_4_7 (feed_root_11_4_8 (feed_root_11_4_9 (feed_root_11_4_10 (feed_root_11_4_11 tail))))))))))))
private theorem ok_root_11_4 (tail : List ℕ) : run_root_11 T4_4 (feed_root_11_4 tail) = some tail := by
  have h12 : allH [] run_root_11_4 tail = some tail := rfl
  have h11 := prepend (f := run_root_11_4) (ok_root_11_4_11 _) h12
  have h10 := prepend (f := run_root_11_4) (ok_root_11_4_10 _) h11
  have h9 := prepend (f := run_root_11_4) (ok_root_11_4_9 _) h10
  have h8 := prepend (f := run_root_11_4) (ok_root_11_4_8 _) h9
  have h7 := prepend (f := run_root_11_4) (ok_root_11_4_7 _) h8
  have h6 := prepend (f := run_root_11_4) (ok_root_11_4_6 _) h7
  have h5 := prepend (f := run_root_11_4) (ok_root_11_4_5 _) h6
  have h4 := prepend (f := run_root_11_4) (ok_root_11_4_4 _) h5
  have h3 := prepend (f := run_root_11_4) (ok_root_11_4_3 _) h4
  have h2 := prepend (f := run_root_11_4) (ok_root_11_4_2 _) h3
  have h1 := prepend (f := run_root_11_4) (ok_root_11_4_1 _) h2
  have h0 := prepend (f := run_root_11_4) (ok_root_11_4_0 _) h1
  exact h0

private def feed_root_11_5 (tail : List ℕ) := [0, 0, 3880642734617348186, 2903717857371686930, 0, 0, 4609506059513230142, 4610244394259783814, 0, 4608441100915221778, 13, 4554520217235113810, 4608528967314253090, 4078159004147939450, 4609355628011668930, 4609505750145782790, 3627728671967152514, 4339156675293186002, 4123124631535024258, 4609355507693954570, 4608968634710901654, 13, 4329762448231032530, 4608915789219447970, 0, 4608555986488238942, 4608625594855687562, 4608678985736512374, 21, 21, 21, 21, 21, 21, 4609004570002219486, 4608924601788302538, 21, 4608977949752967926, 4609215251266864546, 4609874700688302830, 0, 4609768795209425382, 2669361786372756434, 4611110706057625718, 0, 4060962641936595266, 4610094439343175306, 4610112590075925786, 3673239657012103610, 4330686037402126394, 4195806747795437826, 4609935972204873426, 3416930303414589474, 4610147018710664266, 4610165289618617022, 3344380127384070474, 4150427703282902866, 3826362044975704090, 4609830290474853730, 4610617935357441890, 3835747475353782786, 4484230636887083162, 4610279122609682298, 3435819912793209098, 4611048583398552914, 4610802937273635838, 3398915903853013386, 4168996255308548018, 3935020181713737874, 4610419593978136114, 0, 21, 21, 21, 21, 21, 21, 4609919139926803054, 21, 4610025045481718038, 4609733610015196482, 21, 21, 21, 21, 21, 21, 21, 4610618381640803150, 21, 4610322922083337682, 21, 21, 21, 4609672527685293570, 4610200001351607306, 0, 3548737046569422854, 3485299270844637190, 0, 4574346611489751110, 13, 3925186149490066978, 4609786129931928414, 3637008550140126362, 2616323110622369698, 4350358499999449622, 4611295286865391766, 2984611126590490874, 3853805854203504290, 3484664617183086490, 4502486928592430194, 1850895892284204498, 3530677349083086854, 13, 3547666632843478346, 4196374095494808230, 0, 4357770483591241734, 4609680799315813206, 21, 4609698950082134454, 4609786258211709046, 4574950155876114438, 1, 1, 4610489884768207846, 21, 4610420005993849494, 21, 3719037927874084870, 4556706045303112022, 4484464651981889542, 4592638626783051782, 4610226355170542462, 4611066150143000606, 0, 21, 21, 3485483734816866310] ++ tail
private theorem ok_root_11_5 (tail : List ℕ) : run_root_11 T4_5 (feed_root_11_5 tail) = some tail := by rfl

private def feed_root_11_6 (tail : List ℕ) := [0] ++ tail
private theorem ok_root_11_6 (tail : List ℕ) : run_root_11 T4_6 (feed_root_11_6 tail) = some tail := by rfl

private def feed_root_11_7 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_7 (tail : List ℕ) : run_root_11 T4_7 (feed_root_11_7 tail) = some tail := by rfl

private def feed_root_11_8 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_8 (tail : List ℕ) : run_root_11 T4_8 (feed_root_11_8 tail) = some tail := by rfl

private def feed_root_11_9 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_9 (tail : List ℕ) : run_root_11 T4_9 (feed_root_11_9 tail) = some tail := by rfl

private def feed_root_11_10 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_10 (tail : List ℕ) : run_root_11 T4_10 (feed_root_11_10 tail) = some tail := by rfl

private def feed_root_11_11 (tail : List ℕ) := [] ++ tail
private theorem ok_root_11_11 (tail : List ℕ) : run_root_11 T4_11 (feed_root_11_11 tail) = some tail := by rfl

private def feed_root_11 (tail : List ℕ) := (feed_root_11_0 (feed_root_11_1 (feed_root_11_2 (feed_root_11_3 (feed_root_11_4 (feed_root_11_5 (feed_root_11_6 (feed_root_11_7 (feed_root_11_8 (feed_root_11_9 (feed_root_11_10 (feed_root_11_11 tail))))))))))))
private theorem ok_root_11 (tail : List ℕ) : run_root T3_11 (feed_root_11 tail) = some tail := by
  have h12 : allH [] run_root_11 tail = some tail := rfl
  have h11 := prepend (f := run_root_11) (ok_root_11_11 _) h12
  have h10 := prepend (f := run_root_11) (ok_root_11_10 _) h11
  have h9 := prepend (f := run_root_11) (ok_root_11_9 _) h10
  have h8 := prepend (f := run_root_11) (ok_root_11_8 _) h9
  have h7 := prepend (f := run_root_11) (ok_root_11_7 _) h8
  have h6 := prepend (f := run_root_11) (ok_root_11_6 _) h7
  have h5 := prepend (f := run_root_11) (ok_root_11_5 _) h6
  have h4 := prepend (f := run_root_11) (ok_root_11_4 _) h5
  have h3 := prepend (f := run_root_11) (ok_root_11_3 _) h4
  have h2 := prepend (f := run_root_11) (ok_root_11_2 _) h3
  have h1 := prepend (f := run_root_11) (ok_root_11_1 _) h2
  have h0 := prepend (f := run_root_11) (ok_root_11_0 _) h1
  exact h0

private def feed_root (tail : List ℕ) := (feed_root_0 (feed_root_1 (feed_root_2 (feed_root_3 (feed_root_4 (feed_root_5 (feed_root_6 (feed_root_7 (feed_root_8 (feed_root_9 (feed_root_10 (feed_root_11 tail))))))))))))
private theorem ok_root (tail : List ℕ) : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_11.v).add T2_4.v) T1_11 T2_4 L3 L4 L5 (feed_root tail) = some tail := by
  have h12 : allH [] run_root tail = some tail := rfl
  have h11 := prepend (f := run_root) (ok_root_11 _) h12
  have h10 := prepend (f := run_root) (ok_root_10 _) h11
  have h9 := prepend (f := run_root) (ok_root_9 _) h10
  have h8 := prepend (f := run_root) (ok_root_8 _) h9
  have h7 := prepend (f := run_root) (ok_root_7 _) h8
  have h6 := prepend (f := run_root) (ok_root_6 _) h7
  have h5 := prepend (f := run_root) (ok_root_5 _) h6
  have h4 := prepend (f := run_root) (ok_root_4 _) h5
  have h3 := prepend (f := run_root) (ok_root_3 _) h4
  have h2 := prepend (f := run_root) (ok_root_2 _) h3
  have h1 := prepend (f := run_root) (ok_root_1 _) h2
  have h0 := prepend (f := run_root) (ok_root_0 _) h1
  exact h0

def hints : List ℕ := feed_root []

/-- Every original top-level bin accepts its portion of the source hint stream. -/
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_11 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome (ok_root [])

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab11_04
