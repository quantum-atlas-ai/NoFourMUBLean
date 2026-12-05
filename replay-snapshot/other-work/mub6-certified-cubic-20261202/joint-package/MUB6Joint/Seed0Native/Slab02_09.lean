import MUB6Joint.HintSteps
import MUB6Joint.HintOwners
import MUB6Joint.HintTangentData
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private def suffix1273 : List ℕ := []
private def suffix1269 : List ℕ := [3110670350926777346, 0, 3426036478474459354, 5] ++ suffix1273
private def suffix1266 : List ℕ := [3763907775792582662, 3953884556251110494, 3354167665076738802] ++ suffix1269
private def suffix1223 : List ℕ := [0, 9, 0, 2967052280215379150, 5, 4609608839116683482, 0, 5, 5, 5, 0, 0, 1955019631533135970, 0, 13, 2848239942107040498, 339779877204560122, 0, 13, 2363056153576873150, 13, 1948908869807774450, 2738196886142814514, 0, 13, 3698831586281462806, 4121752017712454546, 13, 0, 13, 2695899863601650394, 13, 5, 5, 5, 0, 5, 0, 1151996182835239386, 0, 0, 0, 3706470512405531514] ++ suffix1266
private def suffix1215 : List ℕ := [0, 0, 0, 3116499031019000630, 3751858163582759742, 2945362304964032194, 3517873412828690530, 3607391295542880130] ++ suffix1223
private def suffix1213 : List ℕ := [0, 0] ++ suffix1215
private def suffix1209 : List ℕ := [3073841865358722506, 0, 9, 0] ++ suffix1213
private def suffix1207 : List ℕ := [9, 9] ++ suffix1209
private def suffix1205 : List ℕ := [1841608991790522374, 1264973038988419078] ++ suffix1207
private def suffix1169 : List ℕ := [0, 2832584901132091398, 0, 2544003141033006850, 17, 2498338833821603810, 853603128793088006, 0, 1, 1276870403555598342, 0, 1, 1, 1, 1, 1841107957700288518, 2391408176006173118, 1, 1, 1, 7994935170302662, 0, 1364457649064910854, 17, 306243026454803482, 1625796771743618754, 35631387289590194, 1328049443433355770, 1598160324429689606, 2219717957850764722, 1309551715556530266, 1904087992000059626, 504401092340438186, 1, 1588384605201928534, 2219173330093610362] ++ suffix1205
private def suffix1127 : List ℕ := [0, 3387915642423205894, 4132266662006042630, 2884980999069290502, 3137951308208673542, 0, 13, 13, 13, 3404879646156857782, 13, 2974420080898609742, 13, 13, 5, 5, 13, 13, 0, 5, 5, 4609121079175950494, 4610663457472385822, 5, 5, 3307977202707994754, 5, 5, 5, 5, 21, 5, 5, 5, 5, 5, 5, 2191540755883890466, 3164798507575939754, 5, 5, 5] ++ suffix1169
private def suffix1124 : List ℕ := [0, 2855343597542105094, 13] ++ suffix1127
private def suffix1116 : List ℕ := [0, 3670442026172903662, 4608052258539274270, 3197563866975393442, 4120863473744852746, 3305650782336451978, 4607938646993683994, 4607709657888245050] ++ suffix1124
private def suffix1115 : List ℕ := [3008412855338550402] ++ suffix1116
private def suffix1114 : List ℕ := [0] ++ suffix1115
private def suffix1113 : List ℕ := [2892809563347394566] ++ suffix1114
private def suffix1112 : List ℕ := [0] ++ suffix1113
private def suffix1090 : List ℕ := [0, 2417885582878316642, 5, 5, 615, 2480996940645407066, 1994362054047177034, 2309736915408001346, 1652044982216825746, 2102606877010434850, 1688055886855019234, 17, 5, 5, 2444537470646228906, 5, 5, 5, 5, 5, 5, 5] ++ suffix1112
private def suffix1075 : List ℕ := [0, 13, 13, 13, 615, 13, 1453728201195919714, 13, 13, 13, 13, 1984753095896209202, 1921952925991573474, 13, 13] ++ suffix1090
private def suffix1046 : List ℕ := [0, 3101057239161497498, 3466696888925227066, 2967571928442738690, 3301136371824998546, 13, 13, 615, 3916929840888760222, 615, 3449756412773893606, 1993022369045425214, 2561328357137738782, 1507948183957806494, 2255940713113984126, 4447854065725096758, 4611253335012922642, 5, 5, 13, 13, 615, 4611112288681031114, 615, 3183479463539119954, 2533472569349970882, 3273446974334114714, 2416792525521483530, 5] ++ suffix1075
private def suffix1029 : List ℕ := [0, 13, 13, 13, 615, 13, 615, 13, 13, 13, 13, 13, 615, 13, 615, 13, 13] ++ suffix1046
private def suffix1000 : List ℕ := [0, 1, 1, 1, 1, 3111624369047082122, 3273920634505139666, 2679146614718731762, 17, 3683615917134057574, 3656805068524491590, 1, 1, 615, 2985540493212915410, 2399782520217409282, 2661122982058923890, 1, 1, 1, 1, 1, 1, 1, 1, 3057132281576559650, 3201519796004853058, 1, 1] ++ suffix1029
private def suffix970 : List ℕ := [0, 1, 1, 1, 1, 13, 2814053616313176350, 13, 1, 2460516622111367174, 3056310311005044742, 1, 1, 1023702499935756702, 615, 1151182880367064274, 1940187106928236066, 1, 1, 13, 1, 1, 1, 1, 1, 1, 2154377766291923182, 2795339250818732526, 1, 1] ++ suffix1000
private def suffix939 : List ℕ := [0, 4240212030673993734, 4610465295492915422, 4033925619977256966, 4611463154856849470, 4411525548709732742, 4610883538246001558, 4512561318611562502, 4053237097845503058, 611, 4610297775024775430, 611, 4611541766288961654, 611, 615, 611, 4611495155152073378, 1, 1, 4420453133669261318, 4610637068556829078, 4196482075148546054, 5, 3996683039641247750, 21, 3853403103211905030, 4322687172941115398, 615, 4610430025824764342, 615, 4043868830697525998] ++ suffix970
private def suffix906 : List ℕ := [0, 3260974945001156614, 3707785130076762118, 3027574680374530054, 3492447599647268870, 13, 3626277305383964894, 13, 3353004291632463878, 2963376644233859326, 611, 2756835404361789446, 611, 2332873056742847522, 611, 1864771718849180350, 611, 1, 1, 1, 1, 13, 3779676066624061446, 13, 3528626299991392262, 3224761078738636806, 3590475667125215238, 1, 3433645383662723078, 2729189627020128910, 615, 2549283429597028358, 615] ++ suffix939
private def suffix905 : List ℕ := [2633838986518337282] ++ suffix906
private def suffix904 : List ℕ := [13] ++ suffix905
private def suffix903 : List ℕ := [3809121390050047370] ++ suffix904
private def suffix902 : List ℕ := [13] ++ suffix903
private def suffix901 : List ℕ := [3435945964970766342] ++ suffix902
private def suffix900 : List ℕ := [2777193875525574662] ++ suffix901
private def suffix899 : List ℕ := [4024770109827227654] ++ suffix900
private def suffix898 : List ℕ := [3289557900622143494] ++ suffix899
private def suffix886 : List ℕ := [0, 684545289067159350, 17, 17, 1940917669872016058, 17, 615, 2157019267709541194, 1589231644294781666, 17, 1071379885856923118, 1751590057082363134] ++ suffix898
private def suffix875 : List ℕ := [0, 8356017835601446, 21, 7796702695419406, 21, 13, 13, 8258644529446214, 21, 737902322549529474, 13] ++ suffix886
private def suffix857 : List ℕ := [0, 1930727875621571418, 1956852297668168490, 9, 1309345484843527582, 2003598360939040150, 2551521074196375882, 9, 2282567396031023778, 2886805402644167426, 615, 2687200173408332482, 615, 2454459503929040006, 1767815715930467414, 9, 917985672659894270, 1769912823972036494] ++ suffix875
private def suffix842 : List ℕ := [0, 1911368151622277578, 1362518515703646978, 13, 1487730874105740002, 13, 457110564706585950, 13, 13, 13, 615, 13, 615, 13, 13] ++ suffix857
private def suffix813 : List ℕ := [0, 3012905721127847170, 17, 17, 2094171894810696122, 17, 17, 487, 2886803957366732850, 2067149045276800994, 17, 487, 2274314858562730778, 1409588752950500114, 3647913063644361094, 3602876603312772210, 1, 17, 2706661204759287482, 3021912611706017714, 2337145755879348098, 487, 3328156635729434010, 2607361098776581498, 2877655978902296210, 487, 2697626724333525210, 2012692854291306674, 17] ++ suffix842
private def suffix780 : List ℕ := [0, 1406649202837918118, 487, 268522676579811334, 1715869536618410854, 537841502524626842, 630055205359774010, 7374980595574834, 648516870995392890, 487, 487, 6987481428043002, 819652679306729026, 6214084943808866, 487, 21, 8811772664560554, 2316586696255045638, 487, 1, 1, 13, 1742892735523918718, 7859248244282310, 1652546532055979618, 487, 487, 1191451411403620766, 2039547507780113246, 195163312414385714, 487, 7339342746859354, 1192879976991430738] ++ suffix813
private def suffix748 : List ℕ := [0, 3226902302081299922, 3484310584167065282, 487, 3891045782393579050, 2650485684861470826, 2480228439603398898, 2940294212385016226, 491, 3475311828818167682, 487, 3566847594067330994, 491, 2777122383266785762, 491, 2679551188840721330, 4321312324753543430, 4583615323368202974, 4268574800426622982, 4413524724027523774, 3190961758049863266, 3493485132527028034, 3426833364715554162, 3611884496494540594, 491, 4610552851778224982, 491, 4170329773573002214, 491, 491, 491, 491] ++ suffix780
private def suffix715 : List ℕ := [0, 2432796285992957162, 487, 487, 487, 13, 2307491387604875218, 1334191385531496250, 1408782254600738306, 2144337108704163258, 487, 487, 487, 1612895129419380722, 491, 707812805813672074, 487, 2819833278570164886, 611, 487, 487, 13, 2695628673726780806, 13, 615, 2522340479408796566, 611, 487, 487, 1918761827110483498, 611, 615, 611] ++ suffix748
private def suffix714 : List ℕ := [2804294493864445850] ++ suffix715
private def suffix713 : List ℕ := [13] ++ suffix714
private def suffix712 : List ℕ := [3021913925107392902] ++ suffix713
private def suffix711 : List ℕ := [2255049357254918150] ++ suffix712
private def suffix710 : List ℕ := [3389744741568119630] ++ suffix711
private def suffix709 : List ℕ := [2983427825911664742] ++ suffix710
private def suffix708 : List ℕ := [0] ++ suffix709
private def suffix694 : List ℕ := [0, 13, 1641311209686200326, 13, 1748091208946676542, 438401672548938134, 13, 6627476317104082, 13, 13, 2333031730685513902, 1568699411962699782, 13, 13] ++ suffix708
private def suffix518 : List ℕ := [0, 3180648815723828474, 3117910845451694966, 3298845813197854018, 2685846678890763962, 3044969020987012570, 3289020388313954066, 0, 2702800925340202506, 2973315840851572274, 2594811377264620954, 2946452658619143578, 13, 9, 13, 2514340208036124610, 2549511343782753906, 2792987039337805474, 2396459402598020642, 2703038243649091138, 2288302762678548410, 2504765686551664674, 2036162885079529410, 2297776111452330058, 2909773011626226914, 3234331122699596978, 2873805899028231174, 3342540770736337774, 13, 2919105751441921682, 13, 2865273782404953634, 2747467434721015130, 3044977521171887418, 2666437911838192810, 3072078352585061442, 2477216487153071818, 2738706611223656186, 2279075850429134474, 2630673185653126818, 0, 9, 3154343408050828898, 9, 9, 3072671701519947530, 9, 3081969094534878914, 3298871394023200658, 9, 2595756419847665866, 9, 3554600970962670818, 3789139969536840614, 3934055009371608258, 9, 3109272442153154258, 9, 3459704227129980218, 3708092201494533602, 3734648078926345174, 4059918063908541658, 3018501185980847970, 9, 3009815035531237178, 3262825253926029290, 2711957881027704834, 0, 13, 9, 13, 1955770837788834266, 9, 13, 13, 2414553171264141490, 13, 2153538061541775634, 13, 0, 9, 9, 9, 2496633470918449514, 9, 9, 3770339613881380870, 4140746784323408310, 13, 3451907035898332850, 3368700635271525458, 3977301894069277906, 0, 3125734705018696598, 3526845205137322750, 3188811625687675438, 3815154900862496942, 13, 3234041152168523018, 13, 3405213448697541502, 17, 3314964800777221038, 2954413227456328446, 3490631660641186262, 2675146181239084482, 3008649936104322458, 2558052754299745570, 3044643797918020730, 3517319329429303342, 3860366532009267206, 3544499298739680086, 13, 4003761345760587854, 3598462870712480246, 3188556324979675598, 3778800353101508614, 17, 3269621211822240802, 2792239780790457370, 3440758186925945446, 0, 4482492028251975686, 3509450840227861858, 3753041104421065786, 3934072842075465018, 3815259882546787110, 4418909324147945502, 4609277925491143094, 3481932289045165442, 3662950901212468802, 3788423461617865762, 4041860011351082330, 4608426108586881110, 4175991747349073926, 3886939605236183910, 4607665221098295326, 4609207900377457230, 3107492148413069082, 3351776534887217194, 0, 13, 13, 13, 2666323905207072674, 13, 2495125984643078042, 13, 13, 13, 13, 2900326308233721450, 13, 2873305045602538946, 13, 13, 0, 9, 3037206279655131034, 9, 2928315063267284994, 9, 2892642585324722210, 3190776705088858274, 9, 2361516922227165794, 9, 3680948639543158114, 3414141122178258530, 3581789600004396802, 3671163200804803978, 3978801164071708274, 2820123342432172282, 9, 2730469344691292562, 3082725747511683514] ++ suffix694
private def suffix507 : List ℕ := [0, 2891846925940683890, 13, 2657255039550092674, 13, 2342284592347608218, 13, 13, 17, 2711175288078455630, 13] ++ suffix518
private def suffix306 : List ℕ := [0, 1, 1, 1, 1, 0, 1, 1, 1, 13, 1, 1, 1, 1, 1, 1, 1, 3108591119328342542, 3753146670515220662, 3117849119104667654, 3627687734400094214, 1, 1, 1, 1, 1, 1, 1, 3628223892406071302, 2794891034204454918, 3228049712957726726, 3145344465715769350, 3537895731999674374, 2884742369149808646, 3245794809317343238, 0, 3252547596203323598, 3734999700436979718, 1, 3546419970687774726, 2865176725782786774, 3442125424539201982, 487, 487, 3027156388628394414, 3617562891009388606, 2982348996753633286, 483, 2612755137273263022, 487, 487, 483, 1, 1, 1, 1, 3279296820102033470, 3698891979249700870, 1, 3501401772976259078, 3315377883274063878, 3617791452651032582, 1, 1, 3008843232311243078, 611, 2892145337931780102, 487, 0, 4204173904684896262, 4610341617301069998, 4015638112585228294, 4611084436998504454, 4204165554157326662, 4430303536570336006, 4232224593528201222, 4611577193349095918, 4221941652156665862, 4610244340976935206, 4006568877301047302, 4611171711287500934, 491, 4610455682271007550, 483, 4467566807411794702, 1, 1, 1, 4186142171854811142, 4610377076714209430, 3988695903230885894, 4584177459285958662, 3978782543354716166, 4420899888282755078, 3844263584131694598, 4286411685437874182, 611, 4610235884370444518, 611, 4611295183300272198, 0, 1, 1, 1, 1, 487, 487, 1, 1, 2757788831308853254, 3227138760242626566, 1, 1, 487, 483, 1479417655112474630, 927528242668503046, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2631661894308315142, 487, 1, 1, 0, 1, 1, 1, 17, 3926995167560032262, 3819049071584195478, 3265106511655580222, 3809223639305994246, 4134300101760766358, 3611865151366213638, 3566846678013604670, 483, 3521811024318330098, 2832760497106261010, 3066947488339809770, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3746340636954955782, 3963163737045012998, 1, 3427235441902965678, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3270131012830154758, 3590646933065199622, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 3960706795674705926, 4393852168669700102, 3817268581005910022, 4259451901035462662, 1, 1, 1, 3263998848340090886] ++ suffix507
private def suffix292 : List ℕ := [0, 1, 1, 13, 2793563472195956742, 1, 2865479715186003974, 1, 2162325059740365446, 1792823986941157382, 2001211177580490758, 1, 2820114376826630150, 1] ++ suffix306
private def suffix229 : List ℕ := [0, 3370322643054850054, 3396777403060581038, 3370112021470114014, 3888729274604941550, 3342575247407706710, 3297912922121957582, 3798445060471648366, 3216263720493642742, 3662669314843997314, 0, 3180243702601741134, 3491290929023677174, 3207370853624836678, 3635568802013376902, 2946012721612584114, 3243549192022389914, 2910089520760222710, 3306757933710177166, 3044968510921896918, 3342487303384724382, 3036049255585280758, 3432699956291433054, 2801739126787798314, 3072227576853296418, 2729760723486897290, 3081366700432553034, 3405282938227519950, 1, 3815739072907554822, 3162018378273518430, 3509094436048990942, 3198135183626727974, 3707402379147079958, 17, 3599042931773665742, 3324121302448468262, 3779345152347164678, 3017727199844234214, 3333260425155310470, 3008781599203390182, 3459466750867796486, 0, 4266617677662908582, 3581745490691028154, 3780220447744709510, 3907050771865457842, 3725675523481793390, 4014169550655320494, 4609461973254164950, 3432897858842391866, 3726220700105340362, 3617800392840049690, 4041964920222905562, 4410574836686819334, 4140305473812951046, 3761489073902973742, 4176061969129795822, 4609356763835675030, 3460104819916132358, 3508549332217360862, 3473021805495390214, 3987236318063636486] ++ suffix292
private def suffix218 : List ℕ := [0, 3126644770277945406, 3054108153718239958, 13, 2946329600319287710, 2964229139147518326, 17, 17, 2711799226391589598, 3198267425996746758, 3053633242948169926] ++ suffix229
private def suffix217 : List ℕ := [3128651064420106246] ++ suffix218
private def suffix216 : List ℕ := [2524183681551142918] ++ suffix217
private def suffix215 : List ℕ := [3271780814789047198] ++ suffix216
private def suffix214 : List ℕ := [3090560021474308302] ++ suffix215
private def suffix213 : List ℕ := [2938953436780179462] ++ suffix214
private def suffix212 : List ℕ := [2821349956717416454] ++ suffix213
private def suffix211 : List ℕ := [3136663545525637126] ++ suffix212
private def suffix210 : List ℕ := [2991906479197147142] ++ suffix211
private def suffix209 : List ℕ := [0] ++ suffix210
private def suffix206 : List ℕ := [0, 2531136624490705462, 2126270123894370446] ++ suffix209
private def suffix178 : List ℕ := [0, 0, 4303736038678426690, 0, 4611391697965597134, 3476775045040538486, 4358592716056043526, 3855077655167348822, 0, 3501955340611413986, 4528749693142361426, 3628003843245009242, 0, 3872731998893991810, 2904818574843975650, 3030146276836862706, 2382260890138319658, 4611427952323384378, 3165710935222392362, 3656410491456068170, 2624795684036942210, 0, 4609630421516388450, 0, 4610882956591059470, 3246336199106762002, 3520647237833070714, 5] ++ suffix206
private def suffix147 : List ℕ := [0, 0, 0, 1, 2883854521589411846, 0, 2866253273306353670, 2920867647995801606, 0, 0, 1, 1, 3209906110356725766, 3425402902048452614, 3597073000608191298, 0, 9, 4276504717660827974, 4393747867323420950, 9, 9, 0, 0, 0, 4276249768712638470, 4420417750584979462, 3970005217079161406, 4186221953888137694, 0, 4258174097888973254, 0] ++ suffix178
private def suffix130 : List ℕ := [3353158627861680942, 3011519607500574726, 1, 3745112747797090310, 3690726289866634402, 3547412035555356678, 3619189060594216966, 4177449301459448006, 3600575132716246754, 4204613794123838054, 4078979438005166790, 4276293285397114886, 0, 4267558928334983174, 0, 4589663254257176582, 4170339652789322118] ++ suffix147
private def suffix109 : List ℕ := [0, 3209351303292777342, 3923009768674817714, 0, 4562678592751048858, 13, 0, 3825447250460742994, 4607477292224370570, 0, 13, 4391014642784127354, 21, 21, 0, 0, 0, 4610257353897272634, 4060683513558659078, 3646035569084084230, 3673277670250594310] ++ suffix130
private def suffix81 : List ℕ := [13, 3055384491250333058, 17, 0, 4057748841018997346, 17, 3868597845731789434, 17, 4609250772978244682, 3209254546328220606, 0, 0, 17, 3431749695153105770, 3967676994659543754, 4463072407823756250, 17, 3733490818303355890, 3233591517791095578, 21, 17, 21, 17, 21, 0, 0, 17, 0] ++ suffix109
private def suffix56 : List ℕ := [0, 2074999296531582982, 13, 0, 2408115190415758046, 2507401090295050630, 2543399100757766742, 0, 0, 0, 2309357614371418118, 1702368388194175570, 0, 0, 3242599042918132682, 3044440771142298546, 3026426651415710682, 0, 0, 17, 17, 17, 2577654537148517002, 0, 3915054413286217890] ++ suffix81
private def suffix14 : List ℕ := [0, 2778338347458463034, 3093810223230518230, 0, 2121191155023536390, 1562121399494434822, 2435431457287250934, 1958279008100532230, 2643468368751124486, 1, 2642896107120435822, 0, 890150203869437958, 1208314385015039162, 0, 2660919301261026834, 17, 0, 1931819947687232086, 1183968319672942598, 2417399466327639170, 1832353839713611782, 2562464632575688790, 2030328634411778054, 2615733771582800758, 2264523928220332038, 2633589840132822122, 0, 6125386042607978, 148627280895450074, 1873505705179974902, 6829141273188450, 0, 0, 0, 0, 0, 3262675560299501834, 3181680886764542338, 1750030509574811654, 2784846292923193098, 2919742814700968138] ++ suffix56
private def suffix0 : List ℕ := [0, 0, 1796933180114264422, 1210525077102354438, 0, 0, 0, 0, 0, 0, 0, 5, 3746643912429672026, 3056697870796199018] ++ suffix14

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_2.v).add T2_9.v).add v.v) T1_2 T2_9 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix14 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix14 = some suffix56 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix56 = some suffix81 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix81 = some suffix109 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix109 = some suffix130 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix130 = some suffix147 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix147 = some suffix178 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_9.v).add T3_7.v).add v.v) T1_2 T2_9 T3_7 v L5

private noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_7.v).add T4_0.v).add v.v) T1_2 T2_9 T3_7 T4_0 v

private theorem ok_root_7_0_0 : run_root_7_0 T5_0 suffix178 = some suffix206 := by decide +kernel

private theorem ok_root_7_0_1 : run_root_7_0 T5_1 suffix206 = some suffix206 := by decide +kernel

private theorem ok_root_7_0_2 : run_root_7_0 T5_2 suffix206 = some suffix206 := by decide +kernel

private theorem ok_root_7_0_3 : run_root_7_0 T5_3 suffix206 = some suffix206 := by decide +kernel

private theorem ok_root_7_0_4 : run_root_7_0 T5_4 suffix206 = some suffix206 := by decide +kernel

private theorem ok_root_7_0_5 : run_root_7_0 T5_5 suffix206 = some suffix206 := by decide +kernel

private theorem ok_root_7_0_6 : run_root_7_0 T5_6 suffix206 = some suffix206 := by decide +kernel

private theorem ok_root_7_0_7 : run_root_7_0 T5_7 suffix206 = some suffix206 := by decide +kernel

private theorem ok_root_7_0_8 : run_root_7_0 T5_8 suffix206 = some suffix206 := by decide +kernel

private theorem ok_root_7_0_9 : run_root_7_0 T5_9 suffix206 = some suffix206 := by decide +kernel

private theorem ok_root_7_0_10 : run_root_7_0 T5_10 suffix206 = some suffix209 := by decide +kernel

private theorem ok_root_7_0_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_9.l T3_7.l T4_0.l T5_11.l suffix210 = some suffix211 := by decide +kernel

private theorem ok_root_7_0_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_9.l T3_7.l T4_0.l T5_11.r suffix211 = some suffix212 := by decide +kernel

private theorem ok_root_7_0_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_9.l T3_7.l T4_0.r T5_11.l suffix212 = some suffix213 := by decide +kernel

private theorem ok_root_7_0_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_9.l T3_7.l T4_0.r T5_11.r suffix213 = some suffix214 := by decide +kernel

private theorem ok_root_7_0_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_9.l T3_7.r T4_0.l T5_11.l suffix214 = some suffix215 := by decide +kernel

private theorem ok_root_7_0_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_9.l T3_7.r T4_0.l T5_11.r suffix215 = some suffix216 := by decide +kernel

private theorem ok_root_7_0_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_9.l T3_7.r T4_0.r T5_11.l suffix216 = some suffix217 := by decide +kernel

private theorem ok_root_7_0_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_9.l T3_7.r T4_0.r T5_11.r suffix217 = some suffix218 := by decide +kernel

private theorem ok_root_7_0_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_9.r T3_7.l T4_0.l T5_11.l suffix218 = some suffix229 := by decide +kernel

private theorem ok_root_7_0_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_9.r T3_7.l T4_0.l T5_11.r suffix229 = some suffix292 := by decide +kernel

private theorem ok_root_7_0_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_9.r T3_7.l T4_0.r T5_11.l suffix292 = some suffix306 := by decide +kernel

private theorem ok_root_7_0_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_9.r T3_7.l T4_0.r T5_11.r suffix306 = some suffix507 := by decide +kernel

private theorem ok_root_7_0_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_9.r T3_7.r T4_0.l T5_11.l suffix507 = some suffix518 := by decide +kernel

private theorem ok_root_7_0_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_9.r T3_7.r T4_0.l T5_11.r suffix518 = some suffix694 := by decide +kernel

private theorem ok_root_7_0_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_9.r T3_7.r T4_0.r T5_11.l suffix694 = some suffix708 := by decide +kernel

private theorem ok_root_7_0_11_b15_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.l T3_7.r.l T4_0.r.l T5_11.r.l suffix709 = some suffix710 := by decide +kernel

private theorem ok_root_7_0_11_b15_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.l T3_7.r.l T4_0.r.l T5_11.r.r suffix710 = some suffix711 := by decide +kernel

private theorem ok_root_7_0_11_b15_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.l T3_7.r.l T4_0.r.r T5_11.r.l suffix711 = some suffix712 := by decide +kernel

private theorem ok_root_7_0_11_b15_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.l T3_7.r.l T4_0.r.r T5_11.r.r suffix712 = some suffix713 := by decide +kernel

private theorem ok_root_7_0_11_b15_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.l T3_7.r.r T4_0.r.l T5_11.r.l suffix713 = some suffix714 := by decide +kernel

private theorem ok_root_7_0_11_b15_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.l T3_7.r.r T4_0.r.l T5_11.r.r suffix714 = some suffix715 := by decide +kernel

private theorem ok_root_7_0_11_b15_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.l T3_7.r.r T4_0.r.r T5_11.r.l suffix715 = some suffix715 := by decide +kernel

private theorem ok_root_7_0_11_b15_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.l T3_7.r.r T4_0.r.r T5_11.r.r suffix715 = some suffix715 := by decide +kernel

private theorem ok_root_7_0_11_b15_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.r T3_7.r.l T4_0.r.l T5_11.r.l suffix715 = some suffix748 := by decide +kernel

private theorem ok_root_7_0_11_b15_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.r T3_7.r.l T4_0.r.l T5_11.r.r suffix748 = some suffix780 := by decide +kernel

private theorem ok_root_7_0_11_b15_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.r T3_7.r.l T4_0.r.r T5_11.r.l suffix780 = some suffix813 := by decide +kernel

private theorem ok_root_7_0_11_b15_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.r T3_7.r.l T4_0.r.r T5_11.r.r suffix813 = some suffix842 := by decide +kernel

private theorem ok_root_7_0_11_b15_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.r T3_7.r.r T4_0.r.l T5_11.r.l suffix842 = some suffix857 := by decide +kernel

private theorem ok_root_7_0_11_b15_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.r T3_7.r.r T4_0.r.l T5_11.r.r suffix857 = some suffix875 := by decide +kernel

private theorem ok_root_7_0_11_b15_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.l T2_9.r.r T3_7.r.r T4_0.r.r T5_11.r.l suffix875 = some suffix886 := by decide +kernel

private theorem ok_root_7_0_11_b15_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.l.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.l T2_9.r.r T3_7.r.r T4_0.r.r T5_11.r.r suffix886 = some suffix898 := by decide +kernel

private theorem ok_root_7_0_11_b15_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.l T3_7.r.l T4_0.r.l T5_11.r.l suffix898 = some suffix899 := by decide +kernel

private theorem ok_root_7_0_11_b15_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.l T3_7.r.l T4_0.r.l T5_11.r.r suffix899 = some suffix900 := by decide +kernel

private theorem ok_root_7_0_11_b15_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.l T3_7.r.l T4_0.r.r T5_11.r.l suffix900 = some suffix901 := by decide +kernel

private theorem ok_root_7_0_11_b15_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.l T3_7.r.l T4_0.r.r T5_11.r.r suffix901 = some suffix902 := by decide +kernel

private theorem ok_root_7_0_11_b15_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.l T3_7.r.r T4_0.r.l T5_11.r.l suffix902 = some suffix903 := by decide +kernel

private theorem ok_root_7_0_11_b15_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.l T3_7.r.r T4_0.r.l T5_11.r.r suffix903 = some suffix904 := by decide +kernel

private theorem ok_root_7_0_11_b15_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.l T3_7.r.r T4_0.r.r T5_11.r.l suffix904 = some suffix905 := by decide +kernel

private theorem ok_root_7_0_11_b15_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.l.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.l T3_7.r.r T4_0.r.r T5_11.r.r suffix905 = some suffix906 := by decide +kernel

private theorem ok_root_7_0_11_b15_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.r T3_7.r.l T4_0.r.l T5_11.r.l suffix906 = some suffix939 := by decide +kernel

private theorem ok_root_7_0_11_b15_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.r T3_7.r.l T4_0.r.l T5_11.r.r suffix939 = some suffix970 := by decide +kernel

private theorem ok_root_7_0_11_b15_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.r T3_7.r.l T4_0.r.r T5_11.r.l suffix970 = some suffix1000 := by decide +kernel

private theorem ok_root_7_0_11_b15_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.l.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.r T3_7.r.l T4_0.r.r T5_11.r.r suffix1000 = some suffix1029 := by decide +kernel

private theorem ok_root_7_0_11_b15_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.r T3_7.r.r T4_0.r.l T5_11.r.l suffix1029 = some suffix1046 := by decide +kernel

private theorem ok_root_7_0_11_b15_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.l.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.r T3_7.r.r T4_0.r.l T5_11.r.r suffix1046 = some suffix1075 := by decide +kernel

private theorem ok_root_7_0_11_b15_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.l.v) T1_2.l.r T2_9.r.r T3_7.r.r T4_0.r.r T5_11.r.l suffix1075 = some suffix1090 := by decide +kernel

private theorem ok_root_7_0_11_b15_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.l.r.v).add T2_9.r.r.v).add T3_7.r.r.v).add T4_0.r.r.v).add T5_11.r.r.v) T1_2.l.r T2_9.r.r T3_7.r.r T4_0.r.r T5_11.r.r suffix1090 = some suffix1112 := by decide +kernel

private theorem ok_root_7_0_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_9.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_9.r T3_7.r T4_0.r T5_11.r suffix708 = some suffix1112 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_2.l T2_9.r T3_7.r T4_0.r T5_11.r suffix709 = some suffix1112
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix898)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix715)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix713)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix711)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix710)
            · exact ok_root_7_0_11_b15_b0
            · exact ok_root_7_0_11_b15_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix712)
            · exact ok_root_7_0_11_b15_b2
            · exact ok_root_7_0_11_b15_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix715)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix714)
            · exact ok_root_7_0_11_b15_b4
            · exact ok_root_7_0_11_b15_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix715)
            · exact ok_root_7_0_11_b15_b6
            · exact ok_root_7_0_11_b15_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix842)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix780)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix748)
            · exact ok_root_7_0_11_b15_b8
            · exact ok_root_7_0_11_b15_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix813)
            · exact ok_root_7_0_11_b15_b10
            · exact ok_root_7_0_11_b15_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix875)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix857)
            · exact ok_root_7_0_11_b15_b12
            · exact ok_root_7_0_11_b15_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix886)
            · exact ok_root_7_0_11_b15_b14
            · exact ok_root_7_0_11_b15_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix902)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix900)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix899)
            · exact ok_root_7_0_11_b15_b16
            · exact ok_root_7_0_11_b15_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix901)
            · exact ok_root_7_0_11_b15_b18
            · exact ok_root_7_0_11_b15_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix904)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix903)
            · exact ok_root_7_0_11_b15_b20
            · exact ok_root_7_0_11_b15_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix905)
            · exact ok_root_7_0_11_b15_b22
            · exact ok_root_7_0_11_b15_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1029)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix970)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix939)
            · exact ok_root_7_0_11_b15_b24
            · exact ok_root_7_0_11_b15_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1000)
            · exact ok_root_7_0_11_b15_b26
            · exact ok_root_7_0_11_b15_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1075)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1046)
            · exact ok_root_7_0_11_b15_b28
            · exact ok_root_7_0_11_b15_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1090)
            · exact ok_root_7_0_11_b15_b30
            · exact ok_root_7_0_11_b15_b31

private theorem ok_root_7_0_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_9.l T3_7.l T4_0.l T5_11.l suffix1112 = some suffix1112 := by decide +kernel

private theorem ok_root_7_0_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_9.l T3_7.l T4_0.l T5_11.r suffix1112 = some suffix1112 := by decide +kernel

private theorem ok_root_7_0_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_9.l T3_7.l T4_0.r T5_11.l suffix1112 = some suffix1112 := by decide +kernel

private theorem ok_root_7_0_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_9.l T3_7.l T4_0.r T5_11.r suffix1112 = some suffix1112 := by decide +kernel

private theorem ok_root_7_0_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_9.l T3_7.r T4_0.l T5_11.l suffix1112 = some suffix1112 := by decide +kernel

private theorem ok_root_7_0_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_9.l T3_7.r T4_0.l T5_11.r suffix1112 = some suffix1112 := by decide +kernel

private theorem ok_root_7_0_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_9.l T3_7.r T4_0.r T5_11.l suffix1112 = some suffix1112 := by decide +kernel

private theorem ok_root_7_0_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.l.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_9.l T3_7.r T4_0.r T5_11.r suffix1112 = some suffix1112 := by decide +kernel

private theorem ok_root_7_0_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_9.r T3_7.l T4_0.l T5_11.l suffix1112 = some suffix1112 := by decide +kernel

private theorem ok_root_7_0_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_7.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_9.r T3_7.l T4_0.l T5_11.r suffix1112 = some suffix1113 := by decide +kernel

private theorem ok_root_7_0_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_9.r T3_7.l T4_0.r T5_11.l suffix1113 = some suffix1114 := by decide +kernel

private theorem ok_root_7_0_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_7.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_9.r T3_7.l T4_0.r T5_11.r suffix1114 = some suffix1115 := by decide +kernel

private theorem ok_root_7_0_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_9.r T3_7.r T4_0.l T5_11.l suffix1115 = some suffix1116 := by decide +kernel

private theorem ok_root_7_0_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_7.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_9.r T3_7.r T4_0.l T5_11.r suffix1116 = some suffix1124 := by decide +kernel

private theorem ok_root_7_0_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_9.r T3_7.r T4_0.r T5_11.l suffix1124 = some suffix1127 := by decide +kernel

private theorem ok_root_7_0_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_7.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_9.r T3_7.r T4_0.r T5_11.r suffix1127 = some suffix1169 := by decide +kernel

private theorem ok_root_7_0_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_7.v).add T4_0.v).add T5_11.v) T1_2 T2_9 T3_7 T4_0 T5_11 suffix209 = some suffix1169 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_9 T3_7 T4_0 T5_11 suffix210 = some suffix1169
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1112)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix218)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix214)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix212)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix211)
            · exact ok_root_7_0_11_b0
            · exact ok_root_7_0_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix213)
            · exact ok_root_7_0_11_b2
            · exact ok_root_7_0_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix216)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix215)
            · exact ok_root_7_0_11_b4
            · exact ok_root_7_0_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix217)
            · exact ok_root_7_0_11_b6
            · exact ok_root_7_0_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix507)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix292)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix229)
            · exact ok_root_7_0_11_b8
            · exact ok_root_7_0_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix306)
            · exact ok_root_7_0_11_b10
            · exact ok_root_7_0_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix694)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix518)
            · exact ok_root_7_0_11_b12
            · exact ok_root_7_0_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix708)
            · exact ok_root_7_0_11_b14
            · exact ok_root_7_0_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1112)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1112)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1112)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1112)
            · exact ok_root_7_0_11_b16
            · exact ok_root_7_0_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1112)
            · exact ok_root_7_0_11_b18
            · exact ok_root_7_0_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1112)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1112)
            · exact ok_root_7_0_11_b20
            · exact ok_root_7_0_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1112)
            · exact ok_root_7_0_11_b22
            · exact ok_root_7_0_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1115)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1113)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1112)
            · exact ok_root_7_0_11_b24
            · exact ok_root_7_0_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1114)
            · exact ok_root_7_0_11_b26
            · exact ok_root_7_0_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1124)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1116)
            · exact ok_root_7_0_11_b28
            · exact ok_root_7_0_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1127)
            · exact ok_root_7_0_11_b30
            · exact ok_root_7_0_11_b31

private theorem ok_root_7_0 : run_root_7 T4_0 suffix178 = some suffix1169 := by
  have h12 : allH [] run_root_7_0 suffix1169 = some suffix1169 := rfl
  have h11 := prepend (f := run_root_7_0) ok_root_7_0_11 h12
  have h10 := prepend (f := run_root_7_0) ok_root_7_0_10 h11
  have h9 := prepend (f := run_root_7_0) ok_root_7_0_9 h10
  have h8 := prepend (f := run_root_7_0) ok_root_7_0_8 h9
  have h7 := prepend (f := run_root_7_0) ok_root_7_0_7 h8
  have h6 := prepend (f := run_root_7_0) ok_root_7_0_6 h7
  have h5 := prepend (f := run_root_7_0) ok_root_7_0_5 h6
  have h4 := prepend (f := run_root_7_0) ok_root_7_0_4 h5
  have h3 := prepend (f := run_root_7_0) ok_root_7_0_3 h4
  have h2 := prepend (f := run_root_7_0) ok_root_7_0_2 h3
  have h1 := prepend (f := run_root_7_0) ok_root_7_0_1 h2
  have h0 := prepend (f := run_root_7_0) ok_root_7_0_0 h1
  exact h0

private theorem ok_root_7_1 : run_root_7 T4_1 suffix1169 = some suffix1205 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix1205 = some suffix1207 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix1207 = some suffix1207 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix1207 = some suffix1207 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix1207 = some suffix1207 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix1207 = some suffix1207 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix1207 = some suffix1207 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix1207 = some suffix1209 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix1209 = some suffix1213 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix1213 = some suffix1215 := by decide +kernel

private theorem ok_root_7_11 : run_root_7 T4_11 suffix1215 = some suffix1223 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix178 = some suffix1223 := by
  have h12 : allH [] run_root_7 suffix1223 = some suffix1223 := rfl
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

private theorem ok_root_8 : run_root T3_8 suffix1223 = some suffix1266 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix1266 = some suffix1266 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix1266 = some suffix1269 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix1269 = some suffix1273 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_2.v).add T2_9.v) T1_2 T2_9 L3 L4 L5 suffix0 = some suffix1273 := by
  have h12 : allH [] run_root suffix1273 = some suffix1273 := rfl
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

def hints : List ℕ := suffix0

/-- Every original top-level bin accepts its portion of the source hint stream. -/
theorem checked : subL cfg t2cfg MUB6Joint.HintOwners.hinted T1_2 T2_9 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.Seed0Native.Slab02_09
