import MUB6Joint.FirstArithmetic.Parts.Slab02_00.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_2.v).add T2_0.v).add v.v) T1_2 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1364059839453978622, 1499695315035823502, 1742889835800330230, 3381045020164364794, 3147679663778700358, 1017809862321541086] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix6 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([386795612866670590, 297233562004688246, 0, 0, 369264389672455742, 0, 711564624459033854, 3206233725743042558, 0, 0, 2606913131259108814] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix17 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 0, 738075774277733510, 0, 13, 684322849751788646, 1035717969904045050, 13, 0, 13, 13, 13, 0, 3210411231593810786, 0, 13, 13, 13, 13, 13, 13, 4357778003540904770, 3461825560594803098, 0, 0, 1742202569077533434, 2057604076440349426, 13, 3001979011801905974, 13, 4249867533385042554, 4610670087671182934] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix50 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 1838577504606711806, 0, 0, 0, 13, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 13, 3772116538096544242, 13, 3852750323066112490, 13, 3753767888203393514, 13, 13, 13, 0, 4294446133814995634, 4114372517280058058, 0, 13, 13, 13, 3808233295911479834, 4397167305707167742, 3664144495938685586, 3474834982141340290, 0, 13, 13, 0, 21, 21, 0, 21, 3969782340164717346, 13, 3452267183277611698] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_0.v).add T3_4.v).add v.v) T1_2 T2_0 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix97 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix97 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix97 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix97 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix97 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix99 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([0, 13, 13, 0, 13, 3092178547002428154, 3101071397106576186, 3119147367847955418, 2839871414770346898, 2902825052169735278, 3082678766563822546, 3046799502665018510, 2695254849040366942, 0, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 0, 13, 13, 21, 13, 13, 13, 13, 13, 13, 13, 13, 0, 13, 13, 13, 13, 21, 13, 3236381695899306786, 13, 3371498480561883946, 13, 3465836578476608306, 13, 3164209752744340362, 13, 3362324155640351634, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3389064279165880938, 0, 13, 13, 3065068987872078802, 13, 13, 13, 13, 13, 13, 2983854661073579054, 13, 13, 13, 2830609128566627374, 13, 13, 13, 3254290541183699706, 13, 13, 13, 13, 13, 13, 13, 3209069827057183602, 13, 13, 13, 3037827488251996986, 3166263701618024446, 0, 13, 13, 13, 13, 3371120248763173918, 13, 1429106497863487486, 3397640469896301306, 0, 13, 2884564363131227318, 13, 13, 2677249246833573070, 2514750224492412342, 13, 13, 13, 3172785943458016270, 13, 13, 13, 2929468418437286898, 17, 3145377317768563958, 17, 2820951019015294190, 0, 2488872118434876510, 2750028119488544158, 2326373095150468862, 2763989245152665518, 0, 13, 13, 13, 13, 0, 13, 2921112129181375550, 2966112941024177358, 2506710595192990838, 2749852198139698366, 9, 3083408842015927146, 3272595210385378170, 13, 17, 3101396852070443810, 17, 2930224882134805482, 3200388082866695170, 2686977725858220986, 2543328730368437366, 2966139329776995258, 2903634292194831510, 3201184128358018454, 0, 0, 2821821831171788158, 2515471503583264134, 2281829680026926846, 2244921274565656254, 3128136974899653838, 2371620198977014934, 2029971149582388678, 0, 13, 2560340374198729990, 2470708185836748286, 13, 13, 2470110052178353342, 2344396290318990734, 2317022849228086702, 13, 2217785327944596838, 2002017165774167670, 13, 2110631322369986078, 2695509935746333862, 2605983300475358646, 13, 13, 13, 2452623418956299558, 13, 2434160420105305454, 2245589777450331862, 13, 13, 13, 2083205104494722622, 2597301556720741878, 2560234821526474230, 2155693870013485054, 2579907642799288318] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix297 = some suffix432 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([0, 0, 3109805916324888014, 3546206479276301950, 3180975105009868606, 3573676679323019962, 4321042746835609886, 3591295253738990306, 0, 3253965085209623678, 3109691567610518630, 3573360019630844666, 3519712647885695858, 13, 3370961918971865874, 4059238606368607082, 0, 21, 3726394445997460386, 3744769483892935742, 3879041844464200790, 3951486466133544246, 21, 21, 21, 4112485755680254946, 0, 17, 3235634027460443422, 17, 3037273333888793886, 3626787487629368710, 17, 3244166237822066182, 17, 2964670382251384358, 17, 3662983411576753050, 3582384810803129374, 21, 21, 13, 3370530910573198306, 4140118680765053866, 17, 3734926656161991982, 21, 4607961032968555830, 17, 3423905603241729286, 17, 4499249964978216238, 4607504460714822634, 0, 2794405224292646470, 0, 9, 3583176458449480750, 3353404916750052274, 9, 4609355290006179518, 0, 9, 2956630752411139598, 3253569260503621502, 2811979002820411262, 2542432094470160382, 3518587167674326846, 3645892601798389014, 9, 0, 2983573185690549422, 2866303673774431318, 2830732273009564982, 3406577298927565770, 2749218879530499430, 2686696249670000318, 3343500515789643014, 2622933372262440206, 2506297178263584302, 3172143827976461454, 3235730783569960390, 3199807540522441750, 3254484053984935214, 3879710346196867922, 3055490042588232626, 3047028200500944006, 3690321667730119370, 3790043153914395466, 2965418050015444206, 2930040163171012198, 3681261691824733238, 3645945798542245046, 2812093352822324350, 2704561115092958638, 3473858614835952554, 3609608717537385686, 3281743317849312774, 4221896042443242654, 3843505627735789238, 4608651937706470918, 0, 2523854180460101158, 3127063851187109342, 3154692464337870726, 2388552677835922894, 2172837292097781558, 2946699964098248038, 2902165344350781182, 2937604803887873734, 1, 2172168789732834958, 2739239712424894022, 2586587992746852350, 2731002171258715606, 2596553888772165582, 3491776256267377982, 3627640828315283230, 2568670274802507102, 2344044446832729846, 3261863977234807974, 3298490907752775254, 2523563909817867990, 3324751644279955046, 3262453675467591678, 2334219211682102862, 2010505499005292542, 3054315764681538998, 2973791947588796414, 3137083055716806654, 4608075398510788262, 3672563897013185734, 3092268245720337574, 3807293877172988810, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix432
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix432 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([4499877144862648306, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix434 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix434 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix434 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix434 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix97 = some suffix434 := by
  have h12 : allH [] run_root_4 suffix434 = some suffix434 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_0.v).add T3_5.v).add v.v) T1_2 T2_0 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix434 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix434 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix434 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix434 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix434 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([0, 0, 72053769723931790] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

noncomputable def run_root_5_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_0.v).add T3_5.v).add T4_5.v).add v.v) T1_2 T2_0 T3_5 T4_5 v

theorem ok_root_5_5_0 : run_root_5_5 T5_0 suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_5_5_1 : run_root_5_5 T5_1 suffix437 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_1 ([0, 2425522656941894678, 2506464304563354838, 1983571758866292286, 13, 0, 13, 13, 2632397968538532886, 13, 13, 13, 13, 13, 13, 0, 13, 2415978895937690830, 2109760509706706094, 2163399084972916166, 1758110303041232326, 13, 13, 13, 13, 13, 13, 1830827604323843018] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_5_5_2 : run_root_5_5 T5_2 suffix465 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_2 ([0, 1840441733174959342, 2083574539626184190, 1142533323940011582, 1087962379917983742, 296196093257711614, 7204744703417982, 21, 0, 13, 13, 17, 13, 13, 13, 1706296916773825606, 0, 13, 17, 2740932959869770754, 13, 1975672867046669614, 2488599439450823830, 2281935233285946758, 13, 1597388090743471366, 2200386655661464654, 1867648048293207326, 13, 17, 2912219279618108074, 17, 13, 17, 13, 17, 13, 2174033561142357030, 2704912959396571994, 2525349515942013966, 13, 1804773576296745930, 2425724967064787666, 2111093117287455578, 1598775183909149414, 1957632081214040898, 17, 0, 1390372041172655254, 17, 13, 1651875489179269730, 0, 17, 1372322459405757566, 0, 1831038709977537870, 1309140122372103790, 2155130757028617590, 1741388928943300310, 21, 21, 1740825979791113558, 1124457352955346582, 1749463743138889422, 1151092163190587390, 1182054170790452934, 313501789082853374, 13, 1480549587506343302, 0, 13, 13, 13, 2218145967423020334, 13, 13, 13, 2100946824213314766, 13, 13, 13, 1866750847522061830, 13, 13, 13, 1749551704295603622, 13, 13, 13, 2317339508551720110, 13, 13, 13, 2191115573909650486, 13, 13, 13, 1929897999479283118, 13, 13, 13, 1803682860913483054, 0, 1525163370820574902, 1975523333050277486, 1616154957510995894, 1416909854248058422, 17, 1822216228097703382, 1282809059706421246, 1453017815651172278, 1106984635325804542, 880946314504044382, 1, 1308717909957558030, 791591700893929470, 1507395263041244822, 17, 2056843213149339142, 17, 1399106562130238958, 17, 1885486525348797758, 17, 890375760524324862, 1453290494693871518, 1026377385032781822, 773079825973735254, 197380545383247870, 1290923413957885622, 629928376121298942, 13, 899651206550310198, 0, 13, 13, 13, 1992798860681501806, 13, 5, 13, 13, 21, 13, 1632396541500677446, 21, 13, 1515294155238702318, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1677520498872229054, 13, 13, 13, 0, 13, 17, 1686993890344230214, 17, 21, 17, 1560822732268649662, 17, 21, 21, 1164479576839577206, 449225521418690558, 21, 21, 21, 21, 13, 17, 1741221803993709718, 17, 13, 17, 1606025854494153722, 17, 13, 21, 1160169491476553206, 188504909240135678, 21, 21, 1024982338044878150, 8149723818090238, 13, 0, 13, 1857242271426502094, 1515338135443439342, 13, 13, 13, 1389131792953876110, 1622905557423169150, 13, 1060228282902323054, 13, 13, 13, 1533431698982821582, 13, 13, 13, 1398218157238558270, 13, 1159448212267892726, 13, 1015236267336777558, 1201018564298690558, 1416390885430877542, 142839760907657094, 0, 197776187634253822, 21, 1328558046529695446, 21, 522413902851009862, 404977827618435070, 8309483673652534, 0, 1263549972616027406, 21, 21, 21, 21, 1533959464715434826, 611579159956102150, 21, 745530463081839870, 21, 21, 0, 21, 21, 17, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_5_5_3 : run_root_5_5 T5_3 suffix714 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_5_5_4 : run_root_5_5 T5_4 suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_5_5_5 : run_root_5_5 T5_5 suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_5_5_6 : run_root_5_5 T5_6 suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_5_5_7 : run_root_5_5 T5_7 suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_5_5_8 : run_root_5_5 T5_8 suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_5_5_9 : run_root_5_5 T5_9 suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_5_5_10 : run_root_5_5 T5_10 suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_5_5_11 : run_root_5_5 T5_11 suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix437 = some suffix715 := by
  have h12 : allH [] run_root_5_5 suffix715 = some suffix715 := rfl
  have h11 := prepend (f := run_root_5_5) ok_root_5_5_11 h12
  have h10 := prepend (f := run_root_5_5) ok_root_5_5_10 h11
  have h9 := prepend (f := run_root_5_5) ok_root_5_5_9 h10
  have h8 := prepend (f := run_root_5_5) ok_root_5_5_8 h9
  have h7 := prepend (f := run_root_5_5) ok_root_5_5_7 h8
  have h6 := prepend (f := run_root_5_5) ok_root_5_5_6 h7
  have h5 := prepend (f := run_root_5_5) ok_root_5_5_5 h6
  have h4 := prepend (f := run_root_5_5) ok_root_5_5_4 h5
  have h3 := prepend (f := run_root_5_5) ok_root_5_5_3 h4
  have h2 := prepend (f := run_root_5_5) ok_root_5_5_2 h3
  have h1 := prepend (f := run_root_5_5) ok_root_5_5_1 h2
  have h0 := prepend (f := run_root_5_5) ok_root_5_5_0 h1
  exact h0

noncomputable def run_root_5_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_0.v).add T3_5.v).add T4_6.v).add v.v) T1_2 T2_0 T3_5 T4_6 v

theorem ok_root_5_6_0 : run_root_5_6 T5_0 suffix715 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_5_6_1 : run_root_5_6 T5_1 suffix715 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_1 ([0, 2397164172421889918, 0, 3172759555103955586, 0, 2766960599416454382, 2604259266977791510, 17, 2153952081017191894, 3091246161235016554, 3842766756464212650, 2758050157772085946, 3009508467069549734, 4003704489960643654, 2532236857957809166, 3306016190152833706, 3994698789389187266, 2028264940179028466] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_5_6_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_0.l T3_5.l T4_6.l T5_2.l suffix734 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_0.l T3_5.l T4_6.l T5_2.l ([2380680894503951694] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_5_6_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_0.l T3_5.l T4_6.l T5_2.r suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_0.l T3_5.l T4_6.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_5_6_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_0.l T3_5.l T4_6.r T5_2.l suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_0.l T3_5.l T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_5_6_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_0.l T3_5.l T4_6.r T5_2.r suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_0.l T3_5.l T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_5_6_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_0.l T3_5.r T4_6.l T5_2.l suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_0.l T3_5.r T4_6.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_5_6_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_0.l T3_5.r T4_6.l T5_2.r suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_0.l T3_5.r T4_6.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_5_6_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_0.l T3_5.r T4_6.r T5_2.l suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_0.l T3_5.r T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_5_6_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_0.l T3_5.r T4_6.r T5_2.r suffix735 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_0.l T3_5.r T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_5_6_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_0.r T3_5.l T4_6.l T5_2.l suffix735 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_0.r T3_5.l T4_6.l T5_2.l ([1902674777038872422] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_5_6_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_0.r T3_5.l T4_6.l T5_2.r suffix736 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_0.r T3_5.l T4_6.l T5_2.r ([1840258667320098046] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_5_6_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_0.r T3_5.l T4_6.r T5_2.l suffix737 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_0.r T3_5.l T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_5_6_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_0.r T3_5.l T4_6.r T5_2.r suffix737 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_0.r T3_5.l T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_5_6_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_0.r T3_5.r T4_6.l T5_2.l suffix737 = some suffix738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_0.r T3_5.r T4_6.l T5_2.l ([772465348069817694] ++ tail) = some tail from by
      intro tail
      rfl) suffix738
  | decide +kernel

theorem ok_root_5_6_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_0.r T3_5.r T4_6.l T5_2.r suffix738 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_0.r T3_5.r T4_6.l T5_2.r ([385947908710464950] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_5_6_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_0.r T3_5.r T4_6.r T5_2.l suffix739 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_0.r T3_5.r T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_5_6_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_0.r T3_5.r T4_6.r T5_2.r suffix739 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_0.r.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_0.r T3_5.r T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_5_6_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.r T2_0.l T3_5.l T4_6.l T5_2.l suffix739 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.r T2_0.l T3_5.l T4_6.l T5_2.l ([0, 2821804238659124414, 2506596245434989598, 2255054518435519694, 3083180143254084338, 3038940192438402010, 3844288479277824482, 2786021732945099242, 2561743350243220058] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_5_6_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.r T2_0.l T3_5.l T4_6.l T5_2.r suffix748 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.r T2_0.l T3_5.l T4_6.l T5_2.r ([2480591991405783698] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_5_6_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.r T2_0.l T3_5.l T4_6.r T5_2.l suffix749 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.r T2_0.l T3_5.l T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_5_6_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.r T2_0.l T3_5.l T4_6.r T5_2.r suffix749 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.r T2_0.l T3_5.l T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_5_6_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.r T2_0.l T3_5.r T4_6.l T5_2.l suffix749 = some suffix751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.r T2_0.l T3_5.r T4_6.l T5_2.l ([0, 1994641641301694498] ++ tail) = some tail from by
      intro tail
      rfl) suffix751
  | decide +kernel

theorem ok_root_5_6_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.r T2_0.l T3_5.r T4_6.l T5_2.r suffix751 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.r T2_0.l T3_5.r T4_6.l T5_2.r ([1472674492679690002] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_5_6_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.r T2_0.l T3_5.r T4_6.r T5_2.l suffix752 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.r T2_0.l T3_5.r T4_6.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_5_6_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.r T2_0.l T3_5.r T4_6.r T5_2.r suffix752 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_0.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.r T2_0.l T3_5.r T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_5_6_2_b24_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.l T3_5.l.l T4_6.l.l T5_2.l.l suffix753 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.l T3_5.l.l T4_6.l.l T5_2.l.l ([2569250815973383622] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_5_6_2_b24_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.l T3_5.l.l T4_6.l.l T5_2.l.r suffix754 = some suffix755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.l T3_5.l.l T4_6.l.l T5_2.l.r ([2299677252955733646] ++ tail) = some tail from by
      intro tail
      rfl) suffix755
  | decide +kernel

theorem ok_root_5_6_2_b24_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.l T3_5.l.l T4_6.l.r T5_2.l.l suffix755 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.l T3_5.l.l T4_6.l.r T5_2.l.l ([3181441546427776390] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_5_6_2_b24_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.l T3_5.l.l T4_6.l.r T5_2.l.r suffix756 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.l T3_5.l.l T4_6.l.r T5_2.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_5_6_2_b24_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.l T3_5.l.r T4_6.l.l T5_2.l.l suffix756 = some suffix757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.l T3_5.l.r T4_6.l.l T5_2.l.l ([2118934833961737550] ++ tail) = some tail from by
      intro tail
      rfl) suffix757
  | decide +kernel

theorem ok_root_5_6_2_b24_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.l T3_5.l.r T4_6.l.l T5_2.l.r suffix757 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.l T3_5.l.r T4_6.l.l T5_2.l.r ([1624277900519800430] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_5_6_2_b24_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.l T3_5.l.r T4_6.l.r T5_2.l.l suffix758 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.l T3_5.l.r T4_6.l.r T5_2.l.l ([2659112183056563178] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_5_6_2_b24_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.l T3_5.l.r T4_6.l.r T5_2.l.r suffix759 = some suffix760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.l T3_5.l.r T4_6.l.r T5_2.l.r ([2362570189942946698] ++ tail) = some tail from by
      intro tail
      rfl) suffix760
  | decide +kernel

theorem ok_root_5_6_2_b24_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.r T3_5.l.l T4_6.l.l T5_2.l.l suffix760 = some suffix761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.r T3_5.l.l T4_6.l.l T5_2.l.l ([2280457490078138198] ++ tail) = some tail from by
      intro tail
      rfl) suffix761
  | decide +kernel

theorem ok_root_5_6_2_b24_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.r T3_5.l.l T4_6.l.l T5_2.l.r suffix761 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.r T3_5.l.l T4_6.l.l T5_2.l.r ([1839835299844759550] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_5_6_2_b24_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.r T3_5.l.l T4_6.l.r T5_2.l.l suffix762 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.r T3_5.l.l T4_6.l.r T5_2.l.l ([3009508860558835414] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_5_6_2_b24_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.r T3_5.l.l T4_6.l.r T5_2.l.r suffix763 = some suffix764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.r T3_5.l.l T4_6.l.r T5_2.l.r ([2605140184655003030] ++ tail) = some tail from by
      intro tail
      rfl) suffix764
  | decide +kernel

theorem ok_root_5_6_2_b24_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.r T3_5.l.r T4_6.l.l T5_2.l.l suffix764 = some suffix765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.r T3_5.l.r T4_6.l.l T5_2.l.l ([1668038395739242166] ++ tail) = some tail from by
      intro tail
      rfl) suffix765
  | decide +kernel

theorem ok_root_5_6_2_b24_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.r T3_5.l.r T4_6.l.l T5_2.l.r suffix765 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.r T3_5.l.r T4_6.l.l T5_2.l.r ([943706857971646438] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_5_6_2_b24_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.r T3_5.l.r T4_6.l.r T5_2.l.l suffix766 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_0.r.r T3_5.l.r T4_6.l.r T5_2.l.l ([2352190307220585750] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_5_6_2_b24_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.r T3_5.l.r T4_6.l.r T5_2.l.r suffix767 = some suffix768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_0.r.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_0.r.r T3_5.l.r T4_6.l.r T5_2.l.r ([1902622468632182230] ++ tail) = some tail from by
      intro tail
      rfl) suffix768
  | decide +kernel

theorem ok_root_5_6_2_b24_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_0.r.l T3_5.l.l T4_6.l.l T5_2.l.l suffix768 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_0.r.l T3_5.l.l T4_6.l.l T5_2.l.l ([0, 2749086938387069958, 2677425168061160630, 3253314174410685274, 3325846756725283846, 2631922979515874226, 2524188431802383422, 5, 3109533246124194666, 2505716636866706614, 2334975674793139622, 3009882300285303838, 2992316501844679958, 2379554274825419878, 2181747734614826278, 2856698340538506170, 2767013375559826542, 2920258908708191050, 2857674706389515250, 3501029746215279178, 3636691888137599698, 2785080551344306914, 2686414775545043810, 3334326191535299026, 3379845972333836826, 2658847820424428558, 2506200421705850110, 3271064690536233770, 3307630048537418754, 2523678259136814002, 2316926092347726950, 3081860729880296114, 3028274930668886858] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_5_6_2_b24_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_0.r.l T3_5.l.l T4_6.l.l T5_2.l.r suffix801 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_0.r.l T3_5.l.l T4_6.l.l T5_2.l.r ([0, 2579049662803164694, 2362656978850495822, 9, 9, 2065480975969124230, 1814023714290380486, 2794888846200110358, 1849088292008099486, 1363724843168669662, 2632635573147213230, 9, 2795503919960456510, 2471778177348070406, 3344653679519136362, 2543038458582498382, 2246720933260389446, 3335610832036371002, 9, 2218884838376718086, 1877558061692923518, 3110360756801043510, 9, 1966401784812772838, 1337345428913975198, 2984171344880229518, 2507569806273096466] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_5_6_2_b24_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_0.r.l T3_5.l.l T4_6.l.r T5_2.l.l suffix828 = some suffix829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_0.r.l T3_5.l.l T4_6.l.r T5_2.l.l ([3838898329693975822] ++ tail) = some tail from by
      intro tail
      rfl) suffix829
  | decide +kernel

theorem ok_root_5_6_2_b24_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_0.r.l T3_5.l.l T4_6.l.r T5_2.l.r suffix829 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_0.r.l T3_5.l.l T4_6.l.r T5_2.l.r ([0, 9, 9, 9, 3645928940795951314, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_5_6_2_b24_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_0.r.l T3_5.l.r T4_6.l.l T5_2.l.l suffix836 = some suffix862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_0.r.l T3_5.l.r T4_6.l.l T5_2.l.l ([0, 5, 2389018870565067722, 2902314947197270722, 5, 2262443092478802966, 2028572570952670390, 5, 2559812651609750474, 1884448586968415302, 5, 13, 2524223616560306906, 5, 3163611617917106554, 5, 2380090836508195418, 2947438870465083602, 13, 2154743729439251426, 2901725541088287298, 2785036570661419674, 13, 1992614143038552930, 5, 2568890185685137914] ++ tail) = some tail from by
      intro tail
      rfl) suffix862
  | decide +kernel

theorem ok_root_5_6_2_b24_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_0.r.l T3_5.l.r T4_6.l.l T5_2.l.r suffix862 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_0.r.l T3_5.l.r T4_6.l.l T5_2.l.r ([0, 2173365057406942358, 1814022992736894334, 2830873233526356762, 9, 2002157903137348586, 1480747498094968110, 2596606940083649082, 2372245587324738066, 1650797967381888478, 917806529761583102, 2344255715557768334, 2029884252282469454, 1470592409946397998, 566402425015918414, 2110007031472585626, 1588667330026486918, 2317691351882906490, 17, 3182417724026386842, 2786827866894993642, 2128452206942976698, 17, 2858044296722905242, 2615928167545182226, 499, 693426829640556542, 499, 2192484537218329338, 1551833125325806630, 458861392002842158, 499, 1688432591314352810] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_5_6_2_b24_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_0.r.l T3_5.l.r T4_6.l.r T5_2.l.l suffix895 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_0.r.l T3_5.l.r T4_6.l.r T5_2.l.l ([0, 3145157869851113970, 3771501265490540354, 5, 3491934998330603618, 4176359554361062874, 3208269829169477570] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_5_6_2_b24_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_0.r.l T3_5.l.r T4_6.l.r T5_2.l.r suffix902 = some suffix918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_0.r.l T3_5.l.r T4_6.l.r T5_2.l.r ([0, 9, 3145791453913938466, 2839502707931216194, 2597127175840127186, 3799262215316166338, 9, 3628107657254008250, 3273049964740236650, 3645858103926192146, 3047698682895656874, 4132107075355997506, 3208956181380855594, 2912761960190948986, 4096069241919239126, 3538433124921738266] ++ tail) = some tail from by
      intro tail
      rfl) suffix918
  | decide +kernel

theorem ok_root_5_6_2_b24_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_0.r.r T3_5.l.l T4_6.l.l T5_2.l.l suffix918 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_0.r.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_0.r.r T3_5.l.l T4_6.l.l T5_2.l.l ([0, 2253330340006968694, 1992517385453059750, 2775440033232805110, 2649761455548456502, 2127176774050323742, 1830282246003252766, 2604250471061175430, 2415468722173951366, 2027948048733789750, 1668029514174119846, 2549974179126238670, 2316169628054421358, 1892796079590276574, 1496804767630475038, 2369803805953785182, 2072896083674922670, 2406417543133117678, 2127669354923605558, 3036560850866117662, 2946990235025251678, 2253251175505304710, 1938412617726393742, 2829373278009523106, 499, 2162976872918883790, 1767108706210881406, 2811033424150322462, 503, 2000820898197224806, 1559863958749740734, 2585853442983263382, 503] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel


end MUB6Joint.Seed0Native.Slab02_00
