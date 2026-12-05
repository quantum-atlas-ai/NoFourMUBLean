import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell06_07
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_7.v).add v.v) T1_6 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2582846497032762462, 1, 0, 0, 0, 989697327729996086, 1417358809130594630, 358846149089555310, 862950051196957558, 638078538464883126, 1318529953548530850, 1687636006804100378, 683434445402527122, 80295581125178254, 1201044937147799050, 647537873037292534, 0, 2542581064131078202, 0, 1201194470939186070, 1642274555445375998, 673877662350963978, 1173407613342151978, 13, 1309096143756842770, 1669120231092803426, 0, 1407533607743910782, 1245791718855406030, 5, 1705166620247717498, 1309351384709067890, 0, 1453405714509080266, 2840126503659858226, 13, 0, 1722468535830893938, 0, 3298897962691556426, 1570863878824404922, 2678102469955848818, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_7.v).add T3_1.v).add v.v) T1_6 T2_7 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix43 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix46 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([0, 0, 3208843814083272710, 1, 3388882151916158982, 1, 0, 3353073351686619142] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix54 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([0, 3780334053209645062, 0, 3654726153905152006] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix58 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([3501082525384640330, 4609196895638143798] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix60 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([3862329673992787154] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix61 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix61 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix61 = some suffix61 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix61
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix61 = some suffix63 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix63
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix63 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([0, 1, 1903502072544407558, 953189775093788774, 1371637404921753830, 1498011564437532678, 2110017406049308678, 1508041786587574278, 1868021884654620966, 2057068705111068678, 2435120479807361030, 0, 466985307489695026, 836777034997822658, 602048637291198250, 521212834357442058, 782254281108485474, 773586134990058350, 1052924266992537606, 0, 962468806381270338, 935663004828038150, 1142559920386733402, 1115767312939480098, 1201195037300355926, 1, 1363236577005794190, 1408576373311664582, 682832273485067922, 629053218302719330, 871895385210091186, 827141130041685378, 907924534529619170, 908285483417596702, 1105950890805687586, 1106329431846155110, 13, 980856944136811778, 13, 1160974437789463850, 1246481249686516802, 1264777500962058878, 1408531585459811474, 1444859818799002326, 791120613803505506, 683289541246711362, 1034209440481261458, 872387837301880434, 953259065339803090, 935596879729652734, 1160292638004327978, 3141933649384853678, 0, 1143057534911771310, 1, 611320603823043594, 818442111635420202, 854792322238378662, 962711682419781902, 1165298812843979094, 1, 981094799224337310, 1174740701066294222, 1355166607873142870, 1553298517114482878, 647529359871046898, 665825619644248950, 854659663751279906, 891005523527201710, 990031947788972502, 1174961561169424390, 2629126935521783814, 1346159799183585286, 2218903941023514630, 1, 0, 1272628530299007294, 1, 1497579735855657454, 1705238444969275398, 1, 1832134082381738270, 2084424463871979526, 1381277003944030526, 1741825536180047878, 3843523730191843910, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 3272034431600132102, 3146338699715764230, 0, 1, 2030100605207351302, 2174206893960089606, 1, 0, 1651679506508165126, 3673186881489815194, 0, 0, 1489363703911411958, 1813323689643471198, 1115002148287935222, 1785360600948168042, 1533370609084396374, 2082440860519084038, 1750721586085196874, 2002668078402827490, 1489231332968469834, 0, 961738464687028130, 1150705163095242370, 13, 2291092141544321030, 3577622541119517542] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix196 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([0, 2191530039738863622, 0, 5, 1, 1051670209372354050, 1015975904217658578, 5, 1299166196624520322, 1308595857255297758, 1533582264431014670, 0, 5, 5, 1372112766789218534, 1606150353626067230, 2271486422630265206, 2272041241644142598, 2352763064999833606, 2380277733083230214, 2604463155262074886, 2569138577635364870, 2237048773022675454, 0, 1327137033251976562, 1309378021886522426, 1552290918382433214, 1606664310770102774, 1087953723608528594, 1043225856677246378, 1263778998576477650, 1317461657688995162, 1335880985480262558, 1542456852359411082, 1569909767650931686, 1354602730307450194, 1651963742981714726, 13, 1088490147508385442, 1354079362940319458, 1416848283073934978, 0, 579, 579, 835, 579, 579, 835, 579, 579, 835, 835, 579, 579, 835, 835, 579, 579, 579, 579, 579, 579, 579, 579, 835, 579, 579, 579, 835, 579, 1650885930031871690, 4514379245811037298, 0, 1354700251675488966, 1, 1043569239027348546, 1106976248879379142, 1273173569177646194, 5, 1408413959031091598, 1615936290018914310, 1651485129056448982, 1841107414955216902, 1390913397129737206, 1778452041291526414, 1088811565370570066, 1143207033722368982, 1318442275184833930, 1390896148188754954, 0, 579, 579, 835, 835, 579, 579, 835, 579, 579, 835, 835, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 1616384512504098886, 4451909727403635166, 1904588457133469854, 4608532779749611034, 0, 1867490708034679342, 1948924507402007406, 2156702014988349718, 0, 1740518968830980726, 1912236790349926406, 2137187935852687366, 2237546696449667078, 4608765998305346346, 0, 579, 579, 579, 835, 835, 2110966919513886726, 579, 835, 579, 579, 579, 835, 579, 579, 579, 579, 2155034044838966290, 0, 835, 835, 3362353160619319302, 0, 1, 2371859596688355334, 1, 0, 579, 579, 579, 579, 579, 579, 835, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 2534574483649249286, 2615497929778352134, 2741766454527361030, 1, 3443682119541374982, 0, 0, 0, 2056440840736575494, 2389548891792437254, 2120045088204206086, 2669466658291994630, 2678060974781308934, 3245487136073324354, 3371392930241693426, 0, 0, 1983246718052856702, 2424107493123682622, 3744048206274225974, 2731002173578629998] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix396 = some suffix399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([0, 0, 3019947809705316358] ++ tail) = some tail from by
      intro tail
      rfl) suffix399
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix43 = some suffix399 := by
  have h12 : allH [] run_root_1 suffix399 = some suffix399 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix399 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 0, 3510541429608415238, 3789430363937644550, 3388381212801163270, 0, 3519645385970106374, 3798675083490304006, 3825881382027939846, 4374916522015985758, 4276030638055756022, 1, 0, 0, 4275317558028996614, 0, 4221811027136237574, 4249210874012864518, 4059593810013852398, 3969785515477046118, 3608908129927503878, 0, 3824893983127217626, 4063712332496176550, 0, 3645981605664659074, 3817251083839870250, 3056239752677169058, 3344461384137053946, 0, 0, 3308186854693158918, 2939872063756488710, 0, 0, 0, 3627766120361345030, 0, 3451914945956855814, 1, 0, 3263999330100449694, 3389892767580418054, 3546603557163090214, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_7.v).add T3_3.v).add v.v) T1_6 T2_7 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix445 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([4186002403083997190, 4501192731049259014] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix447 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0, 4338895597856625454] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix449 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([0, 4062917295394068554] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix451 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([3173272122336220882, 3243798179426286258] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix453 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix454 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix454 = some suffix455 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([4330874869186040222] ++ tail) = some tail from by
      intro tail
      rfl) suffix455
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix455 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([0, 0, 8265899868226978, 54039596227322254, 8414986906716202, 702302065411884570, 0, 1508147331524153638, 2110983168082912874, 3906037056185238230] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix465 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([0, 0, 1913147847665197062, 2228171354960584710, 0, 1526102351790563334, 21, 441245075580477446, 90070587922538534, 1035377324458827782, 414197587736207366, 1499212618271457286, 459364855507951822, 162128087479271774, 927545917254975494, 378300689288388790, 0, 1688222729907593222, 1877215747674013702, 1, 1310061064513323014, 1859288743234969606, 1643090182718742534, 2039248302274609158, 1904246132891025414, 747357805649739782, 1445107489189347334, 1201940030224703494, 1706114163419521030, 1697361707499798534, 1877312384563896326, 2147413780926226438, 1274269478764478470, 1913516291820781574, 1625251517267165190, 2075408783125028870, 1589266958436237318, 1913358765120282630, 675537534550949942, 1436311130080362502, 1134605835269955590, 1706272304283000838, 0, 1, 819310688157941766, 1471980309118214150, 1, 1008364900761165830, 1400124973872881670, 1751185971096346630, 864522417590067206, 0, 1, 1, 1895107224110424070, 2183214179981467654, 1, 1, 1, 1, 1553001010301845510, 1922119974250430470, 1832065943264354310, 1, 2039301396752138246, 1, 1895247832892227590, 2219357137340145670, 2093248075632861190, 2336310221965754374, 1805272726334267398, 2048326153808052230, 1, 1508149663438053382, 1922251786930831366, 1805193853454073862, 2111253609363431430, 0, 1291950432890789894, 504401401578930246, 1229119846153338886, 0, 1116380828576276486, 1598001787835359238, 1, 999542350974976006, 1562157648816242694, 1418130877020545030, 1823181829349941254, 0, 549436650495025670, 864688882092097678, 450358188845109742, 0, 1886451370754400262, 2183556712540266502, 1265508205276840022, 1976838824581783558, 1598475944054284294, 2129653932503564294, 1931504941975576582, 783623736637415798, 1418612991789514758, 1035825547706679318, 1697502342068125702, 1364587062079766982, 2102983122225488206, 1571753027199139902, 2211008438805340166, 1544731029977907566, 1107882961372496246, 1688846583142629382, 1346574625832472710, 0, 2273488208016744454, 1886433967479701510, 2273549608902836230, 2111420692298391558, 2390476382525218822, 2066463586093146118, 1445354269696106502, 1931452320027787270, 1769376119918968838, 2129426217439027206, 1877699189670412294, 2345826740403699718, 2462709632303251462, 1373595597085233214, 1940731932138029062, 2156676333442637830, 675396822907089782, 1679656212087844870, 0, 2219278075439669254, 2390226037257682950, 0, 2300368870514892806, 2039239549089308678, 2327706341925896198, 2381556487104782342, 1949501215664914438, 2084407237784412166, 2336511836413222918, 0, 1, 2165208586146562054, 1, 2444448882808496134, 1, 2228382006048333830, 1, 2210349946658578438, 2399421768493588486, 2318304593787895814, 1, 2561142620108079110, 2336235790199029766, 0, 1733258777754337286, 0, 1922093611724398598, 1, 1931241419752554502, 2183302055079387142, 2102220030419566598, 2291256676455686150, 9, 1823129121519640582, 2084144179517980678, 0, 2525522815891726342, 0, 2472032000772112430, 2498816739495157766, 13, 2030829380890345478, 2147650794611236870, 2444782503201341446, 2661148000749412438, 2166121477955625174, 2247028508392013830, 2625207241970040838, 2786496724060603110, 0, 2543659685419311110, 2732775376067108870, 2588546487288111110, 2264524980595253254, 2264551214314283014, 2489634155057782790, 2372479541858836486, 2543536913644822534, 2687976677013078022, 2714805241599229958, 2354851523237765126, 2633959938449596422, 2453728778394681350, 2678811646132215814, 2885686700257337350, 2498642273627389958, 0, 1742512010150330374, 9, 1751897020858613782, 2238056579400212486, 2759673228214632582, 0, 1949449160694169606, 2246519309492903942, 2120410230689570822, 2354447619874373638, 1499344766000889862, 9, 1787346598159900678, 2111359188425367558, 1967771147866415110, 2336854781338763270, 2165701133506854918, 2444739214292377606, 1463641304474456198, 1949800858771488774, 1742697595987890182, 2147695668604641286, 0, 2435564743006969862, 2507481857170612230, 2336354236916236294, 2588941680373956614, 2642782947880665094, 2444712997853765638, 0, 3146267189454225414, 3645129650794938374] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix698 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0, 2156167232879353862, 0, 1, 1, 1, 1, 1, 2264064422372302854, 0, 2282408056117166086, 2516789532696113158, 0, 2534077642947371014, 0, 1, 1, 1, 2039143676920774662, 1, 2650907496656470022, 0, 2471427024084762630, 1, 2552649949625769990, 0, 2282390472554602502, 2453395076347281414, 2030356397363986438, 2273321820924485638, 2327646259677306886, 2543651572250583046, 5, 2327637601081778182, 0, 2552606166779273222, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix735 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix445 = some suffix736 := by
  have h12 : allH [] run_root_3 suffix736 = some suffix736 := rfl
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

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_7.v).add T3_4.v).add v.v) T1_6 T2_7 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix736 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix736 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix736 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix736 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix736 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix736 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix736 = some suffix740 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([0, 5, 1723130385140817326, 1290581458775908350] ++ tail) = some tail from by
      intro tail
      rfl) suffix740
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix740 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([0, 0, 3871366702105106842, 214644858923712510, 7381797513645470, 7371537227648630] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix746 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([3662933079987118086, 3483624955045044230, 4609745505635549414, 0, 0, 0, 21, 21, 21, 0, 8793056411689454, 144032467003990910, 1571118561352327958, 7689085701867922, 1542957868875167850, 21, 531139707638457070, 21, 21, 0, 21, 0, 8441710327162746, 21, 21, 0, 351276656345859434, 1904077070152574338, 7939031382174698, 1930258640441993682, 8643814660433578, 783419893262378210, 21, 178789394912996486, 810388456443135906, 13, 413324020577054150, 2164437024779045554, 8863261861726282, 1220031304580294458, 7830140924267782, 1070414159656504622, 7443524448652258, 7142975749271358, 0, 6730921006829190, 0, 0, 0, 2686537922130086122, 13, 2380372312456661706, 1337912144686861802, 1164127735218564486, 1586037764965863422, 3508309606158559514] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

noncomputable def run_root_4_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_4.v).add T4_9.v).add v.v) T1_6 T2_7 T3_4 T4_9 v

theorem ok_root_4_9_0 : run_root_4_9 T5_0 suffix802 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_4_9_1 : run_root_4_9 T5_1 suffix802 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_4_9_2 : run_root_4_9 T5_2 suffix802 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_4_9_3 : run_root_4_9 T5_3 suffix802 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_4_9_4 : run_root_4_9 T5_4 suffix802 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_4_9_5 : run_root_4_9 T5_5 suffix802 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_4_9_6 : run_root_4_9 T5_6 suffix802 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_4_9_7 : run_root_4_9 T5_7 suffix802 = some suffix804 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_7 ([0, 7796107046283362] ++ tail) = some tail from by
      intro tail
      rfl) suffix804
  | decide +kernel

theorem ok_root_4_9_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.l T4_9.l T5_8.l suffix805 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.l T4_9.l T5_8.l ([0, 8407281878057846, 8258409402451050, 8750707655876750, 21, 21, 0, 1047, 21, 1047, 21, 21, 251, 1251, 251, 1047, 1251, 1047, 251, 21, 251, 1047, 8372655834497870, 21, 21, 8521433568928906, 8328709435245938, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 0, 251, 251, 251, 251, 251, 251, 251, 7638503069755690, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 21, 8460548078462050, 21, 7612054963071122] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_4_9_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.l suffix907 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.l ([441077494521970694] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_4_9_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.r suffix908 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.r ([1598053271810670598] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_4_9_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.l suffix909 = some suffix942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.l ([0, 1047, 231, 1047, 231, 231, 231, 1047, 231, 231, 231, 1229058436668940294, 231, 231, 231, 231, 231, 1047, 231, 1047, 231, 251, 231, 251, 231, 1047, 231, 1220112767191097350, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix942
  | decide +kernel

theorem ok_root_4_9_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.r suffix942 = some suffix971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix971
  | decide +kernel

theorem ok_root_4_9_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.l suffix971 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.l ([0, 1047, 231, 1047, 1047, 1047, 231, 1047, 1047, 1047, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_4_9_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.r suffix983 = some suffix986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.r ([0, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix986
  | decide +kernel

theorem ok_root_4_9_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.l suffix986 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.l ([0, 1047, 231, 1047, 231, 1047, 231, 1047, 231, 231, 231, 231, 231, 1047, 231, 251, 231, 251, 231, 1047, 231, 1047, 231, 231, 231, 231, 231, 1047, 231, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_4_9_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.r suffix1017 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_4_9_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.l suffix1038 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.l ([8539120496189990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_4_9_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.r suffix1039 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.r ([774115142691889158] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_4_9_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.l suffix1040 = some suffix1041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.l ([287859329327783942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1041
  | decide +kernel

theorem ok_root_4_9_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.r suffix1041 = some suffix1064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1064
  | decide +kernel

theorem ok_root_4_9_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.l suffix1064 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_4_9_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.r suffix1065 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.r ([7382176289875090] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_4_9_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.l suffix1066 = some suffix1082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.l ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1082
  | decide +kernel

theorem ok_root_4_9_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.r suffix1082 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.l T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_4_9_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.l suffix1101 = some suffix1134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.l ([0, 1047, 1047, 251, 1047, 1047, 1047, 251, 251, 1047, 1047, 251, 1047, 1047, 1047, 251, 231, 1047, 1047, 251, 251, 251, 1047, 251, 251, 1047, 1047, 251, 251, 251, 1047, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix1134
  | decide +kernel

theorem ok_root_4_9_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.r suffix1134 = some suffix1163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.l.l T5_8.r.r ([0, 1047, 1047, 1047, 1047, 231, 231, 1047, 231, 231, 1047, 231, 231, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1163
  | decide +kernel

theorem ok_root_4_9_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.l suffix1163 = some suffix1196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1196
  | decide +kernel

theorem ok_root_4_9_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.r suffix1196 = some suffix1229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.l T4_9.l.r T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 1047, 1047, 251, 1047, 251, 231, 231, 231, 251, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1229
  | decide +kernel

theorem ok_root_4_9_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.l suffix1229 = some suffix1259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.l ([0, 1047, 1047, 251, 251, 1047, 1047, 251, 1047, 1047, 251, 231, 1047, 251, 251, 251, 1047, 251, 251, 1047, 1047, 251, 251, 251, 1047, 251, 251, 1047, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix1259
  | decide +kernel

theorem ok_root_4_9_8_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.r suffix1259 = some suffix1285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.l.l T5_8.r.r ([0, 1047, 231, 231, 1047, 231, 1047, 231, 231, 231, 231, 1047, 1047, 251, 1047, 1047, 1047, 1047, 1047, 1047, 231, 231, 1047, 1047, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1285
  | decide +kernel

theorem ok_root_4_9_8_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.l suffix1285 = some suffix1318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.l ([0, 251, 231, 251, 231, 251, 251, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 231, 251, 231, 251, 251, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1318
  | decide +kernel

theorem ok_root_4_9_8_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.r suffix1318 = some suffix1351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.l T3_4.l.r T4_9.l.r T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 251, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1351
  | decide +kernel

theorem ok_root_4_9_8_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.l suffix1351 = some suffix1352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.l ([8688430831231814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1352
  | decide +kernel

theorem ok_root_4_9_8_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.r suffix1352 = some suffix1353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.l.l T5_8.r.r ([729386520324317342] ++ tail) = some tail from by
      intro tail
      rfl) suffix1353
  | decide +kernel

theorem ok_root_4_9_8_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.l suffix1353 = some suffix1386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.l ([0, 251, 231, 251, 231, 251, 231, 251, 231, 21, 720574071956455478, 414329709670510798, 231, 251, 231, 251, 231, 251, 251, 251, 251, 251, 231, 251, 231, 251, 747595643967561854, 251, 251, 251, 251, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1386
  | decide +kernel

theorem ok_root_4_9_8_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.r suffix1386 = some suffix1419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.l.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.l T4_9.l.r T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 1229339636943740934, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1419
  | decide +kernel

theorem ok_root_4_9_8_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.l suffix1419 = some suffix1430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.l ([0, 231, 231, 231, 1047, 251, 251, 1047, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix1430
  | decide +kernel

theorem ok_root_4_9_8_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.r suffix1430 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.l.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.l.l T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 1047, 1047, 231, 231, 1047, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_4_9_8_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.l suffix1448 = some suffix1478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.l.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.l ([0, 251, 231, 231, 231, 251, 231, 251, 231, 231, 251, 231, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 231, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1478
  | decide +kernel

theorem ok_root_4_9_8_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.r suffix1478 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_7.l.r.v).add T3_4.l.r.v).add T4_9.l.r.v).add T5_8.r.r.v) T1_6.l.r T2_7.l.r T3_4.l.r T4_9.l.r T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

theorem ok_root_4_9_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.l T2_7.l T3_4.l T4_9.l T5_8.r suffix906 = some suffix1511 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_7.l T3_4.l T4_9.l T5_8.r suffix907 = some suffix1511
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix908)
            · exact ok_root_4_9_8_b1_b0
            · exact ok_root_4_9_8_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix942)
            · exact ok_root_4_9_8_b1_b2
            · exact ok_root_4_9_8_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix983)
            · exact ok_root_4_9_8_b1_b4
            · exact ok_root_4_9_8_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
            · exact ok_root_4_9_8_b1_b6
            · exact ok_root_4_9_8_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1039)
            · exact ok_root_4_9_8_b1_b8
            · exact ok_root_4_9_8_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1041)
            · exact ok_root_4_9_8_b1_b10
            · exact ok_root_4_9_8_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_4_9_8_b1_b12
            · exact ok_root_4_9_8_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1082)
            · exact ok_root_4_9_8_b1_b14
            · exact ok_root_4_9_8_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1351)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1229)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1134)
            · exact ok_root_4_9_8_b1_b16
            · exact ok_root_4_9_8_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
            · exact ok_root_4_9_8_b1_b18
            · exact ok_root_4_9_8_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1259)
            · exact ok_root_4_9_8_b1_b20
            · exact ok_root_4_9_8_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1318)
            · exact ok_root_4_9_8_b1_b22
            · exact ok_root_4_9_8_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1419)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1352)
            · exact ok_root_4_9_8_b1_b24
            · exact ok_root_4_9_8_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1386)
            · exact ok_root_4_9_8_b1_b26
            · exact ok_root_4_9_8_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
            · exact ok_root_4_9_8_b1_b28
            · exact ok_root_4_9_8_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1478)
            · exact ok_root_4_9_8_b1_b30
            · exact ok_root_4_9_8_b1_b31

theorem ok_root_4_9_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.l T4_9.r T5_8.l suffix1511 = some suffix1620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.l T2_7.l T3_4.l T4_9.r T5_8.l ([0, 8610729973531102, 810074919015284742, 1444783450511630342, 7683127595509482, 0, 7876642228741578, 1251, 7995612847920338, 8461754695827710, 304226068982114546, 592430056737351770, 8056825011299474, 8197768725099390, 106217219252513050, 349376414657800354, 1251, 1251, 1251, 1251, 1251, 1251, 1251, 1251, 7823796984461050, 1251, 7907531691923034, 8188964008440874, 21, 124196433314302418, 367355628711201122, 953386530206753438, 8733721068060798, 801076966866599942, 7639053060515330, 485003373302932586, 8689834689188686, 0, 1251, 251, 1251, 1251, 251, 251, 1251, 1251, 261207640209232078, 251, 432344417459368006, 1017556775296114694, 251, 251, 1251, 251, 251, 251, 1251, 1251, 251, 251, 1251, 251, 251, 251, 251, 251, 251, 251, 251, 1309983393820581894, 7771036910291042, 0, 251, 251, 1251, 251, 1251, 251, 1251, 1251, 251, 251, 1251, 251, 251, 251, 1251, 251, 251, 251, 251, 251, 251, 251, 1251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1283020114682971250, 8830426576417270, 495263458754482182, 7726970981959570, 467076935639340586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1620
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
