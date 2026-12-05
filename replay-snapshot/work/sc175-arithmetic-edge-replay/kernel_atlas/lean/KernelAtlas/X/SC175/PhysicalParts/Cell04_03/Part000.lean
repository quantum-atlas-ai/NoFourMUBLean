import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell04_03
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_3.v).add v.v) T1_4 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2085163138005023490, 2525760378302896562, 2822341310390737626, 2912412830877661858, 2227848060436154786, 2065507367635454306, 241962986982844794, 151592142021175698, 135105078982028638, 2732828731767790266] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2659824188157512122, 2452588236642535874, 1498001037727336962, 7548034484574426, 7767756694124474, 494345270478239810, 1751623347545830198, 1143135857616508674, 1570551210975124106, 2074822428222339458, 2471548229095603026, 0, 4609075995365381110] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix23 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 3396249429701827402, 3368699945896434758, 2963376022659660854, 0, 1363750666487839082, 7865548154181314, 1561680352260360434, 504293685584721530, 8291504959084522, 8591318842283514, 1085364028378211750, 882184240839897094, 0, 1499078556854810986, 0, 1760175739324641286, 3083629916781015246, 0, 0, 2002975939423132626, 2048376972970506954, 2633094030840674954, 0, 1624890667588598266, 3165078962274570798, 3939985208154018290, 4331084792690573430, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix54 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 3125505291024288234, 1895263383287966082, 1373496736604453354, 1035824492811900418, 90068918856103714, 0, 0, 0, 1346574742680302006, 0, 2165471804267665098, 0, 1642879691431229074, 9, 0, 9, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix73 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([2585073257475476082, 0, 0, 0, 0, 0, 2614158297420990562] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix80 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2612095666153851522, 2486091199618742506, 2830119247453436026, 2467980114159482610, 3026980749367571586, 0, 3245514027462100962, 0, 2576146866189515138] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix89 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 2362342822963382970, 0, 1217259341614341838, 1280714021669011126, 1576979654566690710, 1649604081208418166, 9, 2072908052082736318, 2136318717312593102, 0, 455865402400243710, 555458792015355902, 1112695769035948030, 1180908946445361150, 752882573758164990, 1496500407049936214, 1523873586541866398, 1766149028102495654, 1243001902563983110, 1811655207330831862, 1225576447065776126, 0, 0, 1704183357374816078, 0, 1253603741873053694, 870718953006616574, 1, 1884204996030762518, 1370513550332145662, 0, 2064208700100309854, 2678026123265954622, 9, 1885778208718770174, 1655382956699619326, 2514551392840970358, 3164283096245350878, 9, 7689832433953830, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_3.v).add T3_7.v).add v.v) T1_4 T2_3 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix132 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix134 = some suffix264 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0, 0, 294267725972529150, 555845467862327294, 906369663204073470, 1686204100287807286, 1141075151974440958, 132919248639639550, 1334792904080592134, 1461139644949056878, 1613769597099637958, 1723103813625182482, 69888554041342498, 980774891152209662, 0, 21, 6494403873828694, 122598562435923966, 6365615585087234, 6107204598665022, 6819086980853142, 294312337613225590, 483788565087465270, 6626856457948734, 7004843770834014, 0, 1666682756902318078, 1495977417471815534, 2216491162429943398, 1910000453646380838, 1793364105553288638, 1077072506720902846, 5505921269939662, 0, 1631269540181241854, 1279988992869675006, 1649508054412660734, 1325257896671735806, 1014571163645030398, 21, 1140891576439451646, 636576684398915582, 2063315646395912190, 1730005568643158014, 2081602483321155582, 1757308409514455038, 1559176310951034878, 978247564642824190, 1658549836979261438, 1149687455015383038, 9, 1532164372366380990, 9, 1541378125188214774, 1370390915879399182, 690295102503358462, 1424601022426804086, 870676238629654526, 2234663701635198646, 1937197775702454158, 2252880221305564910, 1946433471512211414, 1865553344633695878, 1216842055476424622, 1910786969532452630, 196723078556408726, 0, 933506559800111102, 21, 1333689115285688318, 1388031158992113662, 969267084882112510, 284808048414273534, 546311118027771902, 21, 1113329899372056574, 1163119986431102974, 77990555163946926, 258345371655131134, 1531768625707921406, 1094972539461136382, 1577112236213014526, 1162851748879020030, 446779845929078782, 32822618027462350, 7071106400340990, 14984029641879550, 6837928650324298, 21, 0, 33032207387435006, 21, 618824970393518078, 6608684753481374, 21, 240612198310293502, 6724051487813102, 672693596271901918, 6495404584438722, 656775387111487394, 0, 195, 195, 295761924488951990, 267211885044985854, 195, 195, 7066584344521822, 195, 690506346459459582, 21, 195, 195, 480638529353807762, 7694954503378970, 195, 195, 21, 7102223697890258, 195, 8125685196391890, 7941328489186898, 0, 21, 6794352330500730, 6908521083841498, 21, 0, 6248625221086654, 1895107744742528194] ++ tail) = some tail from by
      intro tail
      rfl) suffix264
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix264 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([0, 0, 1263155534399594494, 709687198604435454, 2079815725294238330, 1115179110133890670, 0, 60880311980576766, 0, 1, 21, 1964820604983742462, 1658558556198727678, 1, 1604849002412257278, 1163549419470581758, 1262874609878192126, 150723280408850430, 934762043614662654, 493462546945191934, 7117423890075590, 7109315561582006, 502741553088507902, 7399036875239334, 628272823997771718, 0, 1676758170231926782, 1352516812895735806, 1217663635877736446, 762897122946371582, 2090877731526692862, 1784615648423882750, 1811900897092390910, 1730888596856778750, 1262567399033909246, 1785195391791837182, 1361910173054390270, 1568637037108850686, 988007040077172734, 9, 1964707148624080894, 1992001193385603070, 1947035393998966670, 0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 1983292605968584694, 1283430867655458206, 0, 978797471014563838, 21, 1424354401847586814, 1023622344207060990, 1451648463797334014, 1, 708739458322739198, 105442303410769918, 853118228608511998, 294857082846719998, 1199403689817649150, 429728156125753342, 1604437075915149310, 1208208596473278462, 1640755925019095038, 1244536254571868158, 0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 249496296448569342, 540275923750256638, 429930226287661054, 1760904374967217670, 1170427714835697662, 0, 961370765858320382, 87892942234546174, 466388386968801278, 6864599888391974, 914227872774060258, 0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 1353403981240176638, 0, 195, 195, 8116863819163586, 0, 21, 7215383830032062, 21, 7092998476942630, 7225060684581842, 7312604415962750, 7400827934321846, 21, 8108205416081642, 0, 0, 0, 6775596719501038, 178369393000026110, 6793746890256230, 412662598866739198, 7329922563075042, 2056784480038252550, 1984902617410425914] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_7_3 : run_root_7 T4_3 suffix440 = some suffix443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_3 ([0, 340973590768541694, 106778155653627902] ++ tail) = some tail from by
      intro tail
      rfl) suffix443
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix443 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_4 ([7654183853207254, 7557882281094302, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_7_5 : run_root_7 T4_5 suffix446 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([0, 0, 7795402579593834, 21, 7931716126345322, 21, 0, 7874868048299754] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix454 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([0, 8327153103239258, 0, 8143088336958970] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix458 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([2102096460848289850, 918731893199615506] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix460 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([1345853300011954822] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix461 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix461 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix461 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix132 = some suffix461 := by
  have h12 : allH [] run_root_7 suffix461 = some suffix461 := rfl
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

theorem ok_root_8 : run_root T3_8 suffix461 = some suffix507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 0, 8178358725973146, 0, 7914613793138066, 7348205896839990, 0, 332226252834338290, 0, 0, 8107569435076458, 21, 8301513794226594, 394983117665570822, 7796441032373022, 0, 0, 0, 8081353382135490, 8371246470030722, 8045335728072866, 0, 8063941568128386, 8336431490384870, 8327875898786550, 377974511580889094, 512950764963766278, 21, 0, 0, 8854498792895470, 0, 8723279077806494, 8697354671935534, 972176905902989318, 1089147617024040966, 8221223254316690, 0, 1679074326600479954, 1629767934555452354, 0, 1823005990954405894, 1489924465976774662, 2164712430304858118, 2011880305470701574] ++ tail) = some tail from by
      intro tail
      rfl) suffix507
  | decide +kernel

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_3.v).add T3_9.v).add v.v) T1_4 T2_3 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix507 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([773921238089972690, 0, 0, 1206972678073866802, 4635263212698766, 1576268104948029514, 599515308264184506, 0, 5958593450409222, 1096480390189980450] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix517 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 7488173822540018, 8054500458960922, 0, 0, 6257550247999786, 6565241864394850, 0, 5853187826759602, 17, 4907882923169834, 130613072187209186, 5356346228193194, 4732081682650746, 5888475244599034, 4943256198444842, 301829134533678194, 5365331249567394, 58793058392601866, 0, 6046615688550634, 6213655615305882, 21, 5694814967798106, 6204807638719026, 5958603327813858, 6363060104313274, 6222443118336202, 5154044594788466, 5782715785189746, 5505776646428674, 6002532253276426, 6117044470061194, 6257704724461618, 6512670961547530, 5774108503103698, 6319251127630322, 6020304710629458, 6442319271467386, 5958792398763874, 6266492235880554, 5206984277890962, 5870796823566578, 5532319485703970, 6064216456214666, 0, 21, 5004812265174370, 5721272436094786, 21, 5224516812510746, 5730257482634794, 6029230206293450, 5180785506006146, 0, 21, 21, 6187215905667202, 6494932880775514, 21, 21, 21, 21, 5809138784761770, 6195960442304690, 6064131018192730, 21, 6389568885839842, 21, 6231325135992802, 6565395980073226, 6415965872232322, 6679676595648682, 6134628401764114, 6389560287475746, 21, 5826885556180658, 6248857175701546, 6081886404703834, 6415905709144018, 0, 5576068081145914, 4908089367025034, 5611398423500642, 0, 5338745678796434, 5844245839034338, 21, 5312572190192930, 5861992610445058, 5659897605362882, 6090596581611178, 0, 113144142392923634, 5383181075109170, 338209775080657798, 0, 6319363191166882, 6591904392460474, 5888629318260762, 6468921883810210, 6099632614086538, 6565593204775186, 6336946795591642, 5286363762947674, 5994096560257090, 5585310733628890, 6161127955773386, 6038403132757794, 6689012777007410, 6223018225006186, 6750482650855554, 6170241473943362, 104774659764843562, 6302079991314098, 375166559837377190, 0, 6662204534577250, 6310661662938882, 6679865272359066, 6495302432716426, 6776553735436330, 6442422677927818, 5862293233161554, 6328176522770266, 6126090208261330, 6486428988356330, 6425251231159738, 6838366493890538, 6943859681859418, 23956157185815374, 6460332515620386, 6618602203010442, 536623116055475206, 6100002887692574, 0, 6591672774318458, 6767444520585426, 0, 6626848195869274, 6336646130907586, 6688575059081930, 6732486993418834, 6319225458432498, 6424701382687114, 6662109810260538, 0, 21, 6468518873831786, 21, 6793991084440034, 21, 6565378925967586, 21, 6530185880099114, 6723613867743714, 6635661787576538, 21, 6925541973158442, 6679548165994450, 0, 6064173581998242, 0, 6187121449916626, 21, 6231213500364874, 6477366481320242, 6389457342478330, 6591638465059050, 5, 6072918563329738, 6345399685396482, 0, 6917136755890154, 0, 6873412910996170, 6890919474469434, 9, 6477683713489306, 6547966734440746, 6802950096869922, 7119763494205970, 6715375386867994, 6732864770463890, 7040607389497842, 340561636378393466, 0, 6926026734229954, 7101888234347162, 6969938664364370, 6627028777539722, 6635850497816770, 6846853424503234, 6732538927364186, 6899561405741410, 7128473981417858, 7163589868853498, 6803147812370450, 7049309244856698, 6899836292249490, 7084416504625426, 7268837925009962, 6899708055623066, 0, 6161085081556954, 5, 6310850381616802, 6697671913281626, 0, 0, 6310532855822202, 6583048278907066, 6459980621690642, 6679728101759074, 5879730901022098, 5, 6099530206025002, 6415940161263346, 6451502121563682, 6759158857979890, 6592162426287506, 6847034048198530, 5950460422722302, 6407504627635602, 6187869135573582, 6556952435438866, 0, 6767662985247138, 6829158444407122, 6626865820448826, 6978940651657538, 7022826807810282, 6811806902638338] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix750 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0, 0, 6389569724196530, 0, 21, 21, 21, 21, 21, 6947474370703562, 0, 6627097874601610, 142043208497008646, 0, 6872800236005634, 0, 21, 21, 21, 6275134263834234, 21, 6978070035564682, 0, 6820431272286210, 21, 6978941167621914, 0, 6600649491175090, 6776407924611090, 6310550606255290, 6565379345594010, 6741636020663554, 6943722502911762, 1, 6715196353041538, 0, 6917265680570002] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix787 = some suffix788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix788
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix788 = some suffix788 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix788
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix788 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([161661180651573254, 8908108926685326] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix790 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 918467927088484358] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix792 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([0, 2390875495177646150] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix794 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([1966668344688820230, 3083629916781015246] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix796 = some suffix797 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix797
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix797 = some suffix797 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix797
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix797 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([990007463088373766] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix507 = some suffix798 := by
  have h12 : allH [] run_root_9 suffix798 = some suffix798 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add v.v) T1_4 T2_3 T3_10 v L5

theorem ok_root_10_0 : run_root_10 T4_0 suffix798 = some suffix861 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_0 ([1619475152683138490, 8133330414062178, 7857129866348938, 0, 0, 0, 0, 17, 17, 17, 0, 211677280516938594, 112598466294643434, 5844278642883790, 1864497394757864346, 1325067866104569854, 17, 4810944823630586, 17, 17, 0, 17, 0, 1378109661700798226, 17, 17, 0, 302031400020736466, 177377102746279014, 3895620481506769630, 3481921908041661762, 1004311029967656722, 194323009010399690, 17, 2035634145500519394, 816022342139205714, 9, 2936354959298390538, 3653591548998756962, 1130412300285449434, 582164937544038426, 4422541917279421994, 2945669673195846186, 0, 17, 0, 4156828342610988134, 4050601528935370750, 4607892241327180498, 4501674318091267686, 17, 4608538053900389018, 0, 4607310874468100054, 0, 0, 0, 1966386377740725614, 9, 3532147354402552262, 4009510223188537202, 0, 4049585056526629502] ++ tail) = some tail from by
      intro tail
      rfl) suffix861
  | decide +kernel

noncomputable def run_root_10_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_3.v).add T3_10.v).add T4_1.v).add v.v) T1_4 T2_3 T3_10 T4_1 v

theorem ok_root_10_1_0 : run_root_10_1 T5_0 suffix861 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_0 ([0, 1751482445828668218, 3191873465617533338] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_10_1_1 : run_root_10_1 T5_1 suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_10_1_2 : run_root_10_1 T5_2 suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_10_1_3 : run_root_10_1 T5_3 suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_10_1_4 : run_root_10_1 T5_4 suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_10_1_5 : run_root_10_1 T5_5 suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_10_1_6 : run_root_10_1 T5_6 suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_10_1_7 : run_root_10_1 T5_7 suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_10_1_8 : run_root_10_1 T5_8 suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_10_1_9 : run_root_10_1 T5_9 suffix864 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_1 T5_9 ([0, 2224785777851099250] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_10_1_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.l T4_1.l T5_10.l suffix867 = some suffix968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_3.l T3_10.l T4_1.l T5_10.l ([0, 869202672190077074, 1297044611439646346, 355792624033527802, 17, 17, 0, 1551, 1551, 1551, 1551, 1551, 17, 1551, 1551, 17, 17, 1551, 17, 1551, 1551, 1551, 995303470673549010, 17, 17, 950267680155678594, 1477188759785174314, 0, 247900288281736094, 5347850808333666, 1343, 1343, 17, 202670752208508018, 1343, 647, 17, 839, 409889137621987998, 50076121617658898, 17, 839, 1333073683701707526, 1551, 1343, 1343, 1343, 1343, 1343, 467, 1343, 647, 1343, 1343, 1343, 1343, 1343, 839, 1343, 1343, 0, 467, 467, 467, 467, 467, 467, 467, 2504008783624521234, 0, 17, 467, 2161735427011855350, 647, 17, 17, 3206569656166745506, 839, 17, 1551, 17, 3035433007723963586, 1343, 467, 1343, 647, 17, 467, 3377706639642420250, 647, 17, 467, 1343, 1343, 467, 17, 1343, 17, 1139418839180023138, 17, 2269821525633427002] ++ tail) = some tail from by
      intro tail
      rfl) suffix968
  | decide +kernel

theorem ok_root_10_1_10_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.l suffix969 = some suffix970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.l ([4889955494722202] ++ tail) = some tail from by
      intro tail
      rfl) suffix970
  | decide +kernel

theorem ok_root_10_1_10_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.r suffix970 = some suffix971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.r ([5896763902163906] ++ tail) = some tail from by
      intro tail
      rfl) suffix971
  | decide +kernel

theorem ok_root_10_1_10_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.l suffix971 = some suffix1004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.l ([0, 5862069668239234, 6292914665076882, 1551, 455, 1551, 6125703031896378, 1551, 1551, 5400464124008066, 839, 1551, 6011551659603874, 839, 839, 1551, 1551, 5906084442781514, 839, 1551, 6407255242487882, 839, 839, 647, 647, 839, 839, 1551, 6055557852600170, 839, 839, 1551, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix1004
  | decide +kernel

theorem ok_root_10_1_10_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.r suffix1004 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.r ([0, 6627054245419362, 455, 455, 6653296361364050, 455, 455, 6275339675637914, 455, 455, 839, 455, 455, 6679847907940690, 6926060972349962, 455, 455, 839, 7128199011130178, 455, 455, 839, 839, 455, 455, 839, 839, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_10_1_10_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.l suffix1033 = some suffix1034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.l ([1369101350292417482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1034
  | decide +kernel

theorem ok_root_10_1_10_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.r suffix1034 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.r ([509634825099239422] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_10_1_10_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.l suffix1035 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.l ([0, 607993791000320098, 5667988534967098, 1551, 1551, 17, 1918987602512588798, 1551, 1649009205306388478, 17, 839, 1551, 1551, 1551, 2143719731405212114, 1823964598884466382, 839, 647, 647, 2283331383036153794, 2171409118070378494, 1551, 647, 839, 839, 1551, 839, 839, 839, 1551, 1551] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_10_1_10_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.r suffix1066 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.r ([0, 6758415421611230, 6846419393731638, 839, 5993439639804554, 6758501501295602, 1122281665711484926, 839, 7629116097416766, 647, 7602770944175502, 1669077618460217342, 1721691656201138174, 839, 839, 839, 455, 839, 839, 839, 1263876917491363838] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_10_1_10_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.l suffix1087 = some suffix1088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.l ([553950732575389930] ++ tail) = some tail from by
      intro tail
      rfl) suffix1088
  | decide +kernel

theorem ok_root_10_1_10_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.r suffix1088 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.r ([5118456336382626] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_10_1_10_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.l suffix1089 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.l ([4538241277311074] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_10_1_10_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.r suffix1090 = some suffix1091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.r ([5549387626846690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1091
  | decide +kernel

theorem ok_root_10_1_10_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.l suffix1091 = some suffix1092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1092
  | decide +kernel

theorem ok_root_10_1_10_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.r suffix1092 = some suffix1093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.r ([1148424642167610470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1093
  | decide +kernel

theorem ok_root_10_1_10_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.l suffix1093 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.l ([0, 839, 1551, 761116204398556786, 2359892797121128250, 839, 839, 839, 839, 839, 1551, 839, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_10_1_10_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.r suffix1109 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.l T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.r ([0, 5004159195281546, 5975838914173538, 1819460523799628314, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

theorem ok_root_10_1_10_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.l suffix1128 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 839, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_10_1_10_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.r suffix1161 = some suffix1190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.l.l T5_10.r.r ([0, 467, 467, 839, 467, 467, 467, 467, 839, 839, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix1190
  | decide +kernel

theorem ok_root_10_1_10_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.l suffix1190 = some suffix1223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.l ([0, 839, 467, 647, 647, 467, 467, 647, 647, 839, 839, 5629196801693138, 839, 839, 467, 839, 839, 467, 467, 647, 647, 467, 467, 467, 467, 839, 467, 1343, 839, 467, 467, 839, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix1223
  | decide +kernel

theorem ok_root_10_1_10_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.r suffix1223 = some suffix1256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.l T4_1.l.r T5_10.r.r ([0, 839, 6987642129562122, 6750208053811482, 6987616426875354, 467, 467, 647, 7207381003041522, 839, 839, 839, 6706253392025890, 467, 839, 839, 455, 467, 467, 647, 7040401507850714, 467, 467, 467, 467, 467, 839, 839, 839, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix1256
  | decide +kernel

theorem ok_root_10_1_10_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.l suffix1256 = some suffix1286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix1286
  | decide +kernel

theorem ok_root_10_1_10_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.r suffix1286 = some suffix1312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.l.l T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix1312
  | decide +kernel

theorem ok_root_10_1_10_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.l suffix1312 = some suffix1345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.l ([0, 467, 467, 647, 467, 467, 467, 647, 467, 467, 467, 839, 839, 467, 467, 1551, 839, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix1345
  | decide +kernel

theorem ok_root_10_1_10_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.r suffix1345 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.l T3_10.l.r T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 647, 467, 467, 467, 467, 467, 467, 839, 839, 467, 467, 467, 839, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_10_1_10_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.l suffix1378 = some suffix1379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.l ([580972579355555786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1379
  | decide +kernel

theorem ok_root_10_1_10_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.r suffix1379 = some suffix1396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.l.l T5_10.r.r ([0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 467, 467, 467, 467, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix1396
  | decide +kernel

theorem ok_root_10_1_10_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.l suffix1396 = some suffix1429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.l ([0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 467, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix1429
  | decide +kernel

theorem ok_root_10_1_10_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.r suffix1429 = some suffix1462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.l T4_1.l.r T5_10.r.r ([0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 467, 467, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix1462
  | decide +kernel

theorem ok_root_10_1_10_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.l suffix1462 = some suffix1473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.l ([0, 467, 467, 839, 467, 467, 467, 467, 467, 839, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix1473
  | decide +kernel

theorem ok_root_10_1_10_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.r suffix1473 = some suffix1491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.l.l T5_10.r.r ([0, 467, 839, 467, 467, 839, 839, 467, 467, 467, 467, 467, 467, 467, 467, 839, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix1491
  | decide +kernel

theorem ok_root_10_1_10_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.l suffix1491 = some suffix1521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.l ([0, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 467, 467, 839, 467, 467, 467, 839, 467, 839, 839, 839, 839, 839, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix1521
  | decide +kernel

theorem ok_root_10_1_10_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.r suffix1521 = some suffix1554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_3.l.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.l.r T2_3.l.r T3_10.l.r T4_1.l.r T5_10.r.r ([0, 839, 839, 839, 839, 467, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 839, 467, 467, 467, 467, 467, 467, 467, 467, 839, 839, 839, 839, 467, 467, 839, 839] ++ tail) = some tail from by
      intro tail
      rfl) suffix1554
  | decide +kernel

theorem ok_root_10_1_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_3.l T3_10.l T4_1.l T5_10.r suffix968 = some suffix1554 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_3.l T3_10.l T4_1.l T5_10.r suffix969 = some suffix1554
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1128)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix970)
            · exact ok_root_10_1_10_b1_b0
            · exact ok_root_10_1_10_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1004)
            · exact ok_root_10_1_10_b1_b2
            · exact ok_root_10_1_10_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1034)
            · exact ok_root_10_1_10_b1_b4
            · exact ok_root_10_1_10_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
            · exact ok_root_10_1_10_b1_b6
            · exact ok_root_10_1_10_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1088)
            · exact ok_root_10_1_10_b1_b8
            · exact ok_root_10_1_10_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
            · exact ok_root_10_1_10_b1_b10
            · exact ok_root_10_1_10_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
            · exact ok_root_10_1_10_b1_b12
            · exact ok_root_10_1_10_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
            · exact ok_root_10_1_10_b1_b14
            · exact ok_root_10_1_10_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
            · exact ok_root_10_1_10_b1_b16
            · exact ok_root_10_1_10_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
            · exact ok_root_10_1_10_b1_b18
            · exact ok_root_10_1_10_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
            · exact ok_root_10_1_10_b1_b20
            · exact ok_root_10_1_10_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1345)
            · exact ok_root_10_1_10_b1_b22
            · exact ok_root_10_1_10_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1379)
            · exact ok_root_10_1_10_b1_b24
            · exact ok_root_10_1_10_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
            · exact ok_root_10_1_10_b1_b26
            · exact ok_root_10_1_10_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1473)
            · exact ok_root_10_1_10_b1_b28
            · exact ok_root_10_1_10_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1521)
            · exact ok_root_10_1_10_b1_b30
            · exact ok_root_10_1_10_b1_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_03
