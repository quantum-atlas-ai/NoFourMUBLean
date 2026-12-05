import MUB6Joint.FirstArithmetic.Parts.Slab03_00.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_3.v).add T2_0.v).add v.v) T1_3 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix1 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 1355580440970361982, 2503998817272519082, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix5 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 1772247090580168502, 0, 0, 594471335549578106, 1472673503395666722, 864440447686846954, 0, 2012471324572531298, 2390993595495636006, 2551984088287308458, 0, 3925724261192309018, 0, 3944489321402210994, 4457864348127746306, 3862584355600562610, 4439168252937083706, 4222933898047498282, 4610331443808958834, 13, 13, 17, 3979617589084034850, 5, 4610279535597106554, 4610174287079282474, 4610235263292053226, 4609295149946747186, 4609962686892668706, 4609444468662614218, 3638006906821499402, 4340229798850156746, 4258348948952979018, 4609699934021727474, 4438273082934695810, 0, 0, 0, 2301299834458605698, 3129997650645121370, 17, 3137949018799834546, 0, 3138124940261451770, 3476044445685307738, 13, 4025378046722787234, 13, 3484229210545186906, 13, 13, 13, 3638394682846745722, 3547883413295863498, 17, 3934976563313496774, 4187090413150016738, 4610376000936235878, 4610287558647227578, 2813760214024784266, 13, 4330810940506248014, 4609858212471525830, 4611515762422461830, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_0.v).add T3_3.v).add v.v) T1_3 T2_0 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix71 = some suffix71 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix71
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix71 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([0, 0, 1902209339192831998, 1834109704365772034, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix78 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 0, 13, 4303136674685098554, 13, 4474528546812176578, 13, 13, 13, 13, 13, 13, 13, 4609311854681150922, 4501234701519820714, 4609566975042950322, 4609549631633323618, 4608335913230800626, 4608819401802056762, 4608810785824728530, 4609593045661963802, 4609566983485503354, 4608872100916041434, 0, 4609575109068774258, 4609759852406774242, 4609874510534638242, 4608677813419141842, 4609161761341037490, 4609082467655616866, 4609399246919248474, 13, 13, 13, 5, 4609593848002549706, 4608599993212041306, 4527922399429007714, 4608942877241587506, 4609180500308252762, 5, 4608977877097625610, 5, 0, 13, 21, 13, 21, 13, 13, 13, 4609769302006186974, 21, 4609188803043279726, 21, 21, 13, 21, 4609127161546393082, 21, 0, 21, 21, 21, 21, 21, 21, 13, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 13, 4608006128144098690, 0, 13, 4608378780498930506, 13, 4608757046506588674, 13, 13, 13, 13, 13, 13, 4607672082859378642, 4608199830987716850, 4608173313793296074, 4608529555291895778, 4607355431983286410, 4607311537334191754, 4607759991843587978, 4608225892916955018, 4608529426610436242, 4607759871718533170, 4608370852140566154, 0, 21, 21, 21, 21, 13, 13, 21, 13, 13, 21, 21, 13, 21, 21, 21, 21, 21, 4607742451239511466, 21, 21, 4608538089551693498, 21, 21, 21, 4608041312117598050, 21, 3970318903234509018, 4609452419351615890, 4555496583609878418, 4609303040129489082, 4608449870856112386, 13, 4608476362097141834, 0, 4177134665829716998, 5, 4609655902566683246, 4609594484244624482, 4608952343856772038, 4608943555761936218, 4609251135902651450, 4609075351187232434, 4608406839771661618, 0, 4608306002709533930, 4608556734087657010, 4607831125275977170, 4608679389890298898, 4608494766165784178, 4609233543741576442, 4609049160451282682, 4608609064053785746, 4608415790265104010, 0, 4608934389773539730, 4608995824927136162, 0, 4600101570696141854, 4609293530527279850, 4609733386390522770, 13, 4123027873316785114, 4455678519281535626, 4267187041589611274, 4510152723367398242, 13, 4204004705629014938, 4608819938063399402, 4608978147168876770, 4608173236491622794, 4609013117077297778, 4608406298270214266, 4609065880415557986, 4608925327853762930, 4608313905109686570, 4608925173209790986, 4609294295139981770, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 13, 4348155077833927410, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4608476632587634762, 4608977949508311338, 21, 21, 4609285404473842242, 4609075153056676250, 4609012811959097802, 4608810682057480554, 4609083631221692978, 4608952394569603226, 4608688279884765266, 4608670662029588514, 4608969668861131082, 4608556630597408778, 0, 0, 0, 13, 13, 4384254735458038726, 4609663500457067198, 4609408198650717282, 13, 4609400601230119478, 4609427032241135942] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix310 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 21, 21, 21, 21, 21, 13, 21, 4609488570243027654, 21, 21, 4609233612318798822, 21, 4608512504372360650, 0, 21, 21, 21, 21, 4608767392536558122, 21, 21, 21, 4608671185713133850, 3862962939756154886] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix335 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([4609778556981895726, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix337 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix337 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix337 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix337 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix71 = some suffix337 := by
  have h12 : allH [] run_root_3 suffix337 = some suffix337 := rfl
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
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_0.v).add T3_4.v).add v.v) T1_3 T2_0 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix337 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix337 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix337 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix337 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix337 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([0, 1663742099923553642, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

noncomputable def run_root_4_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_4.v).add T4_5.v).add v.v) T1_3 T2_0 T3_4 T4_5 v

theorem ok_root_4_5_0 : run_root_4_5 T5_0 suffix340 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_5 T5_0 ([0, 4598181183654611138, 4544138074117744746, 4607276343982123034, 4607347245377406698] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_4_5_1_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_0.l T3_4.l T4_5.l T5_1.l suffix346 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_0.l T3_4.l T4_5.l T5_1.l ([0, 13, 13, 13, 3978710375026641554, 13, 13, 13, 13, 13, 13, 4607513353627486514, 4608599258617813554, 4607777334879692834, 4608678569098496258, 4608260033826056674, 4607249470715930562, 4608326382040787082, 4607610200689920218, 4608432330268105178, 4607926228783393186] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_4_5_1_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_0.l T3_4.l T4_5.l T5_1.r suffix367 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_0.l T3_4.l T4_5.l T5_1.r ([0, 3646033340808080258, 3844156539805641466, 3871565165402508162, 13, 13, 3484167636728531690, 3789955014795561890, 13, 3362473689942281130, 5, 4609496407895316970, 4240262201854352010, 4609399075648915834, 4493185059952015962, 4609259025337694922, 4609020895532112586, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_4_5_1_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_0.l T3_4.l T4_5.r T5_1.l suffix385 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_0.l T3_4.l T4_5.r T5_1.l ([0, 13, 4131885538714184210, 21, 21, 13, 13, 21, 13, 4149653646795090602, 21, 21, 13, 13, 13, 13, 4607979722127460162, 4608766632856569882, 21, 21, 4607390418473223898, 4608388220720080778, 21, 4607812605075638258, 4608502836149594322, 21, 21, 13, 4608005719698622578, 4607241159727736522, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_4_5_1_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_0.l T3_4.l T4_5.r T5_1.r suffix416 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_0.l T3_4.l T4_5.r T5_1.r ([0, 3979273324493466258, 4006655561769388850, 21, 3735938207328717346, 3673292432555920034, 21, 21, 4024089418617621290, 4069538830961069010, 21, 4312698026140035986, 3735683120781978314, 3664100515506948938, 4032823938963974762, 3961267721884158722, 4609478927093631234, 4610033097797917162, 21, 4609337803318683746, 4610138101401999706, 21, 21, 4609180006194387378, 21, 21, 4608915754297010522, 4609751271162354258, 21, 4609566896479570226] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_4_5_1_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_0.l T3_4.r T4_5.l T5_1.l suffix446 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_0.l T3_4.r T4_5.l T5_1.l ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_4_5_1_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_0.l T3_4.r T4_5.l T5_1.r suffix449 = some suffix471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_0.l T3_4.r T4_5.l T5_1.r ([0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3443960696462555690, 4041954284451588266, 3826599538719959378, 13, 13, 13, 3960502463384496626, 3664294030642879146, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix471
  | decide +kernel

theorem ok_root_4_5_1_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_0.l T3_4.r T4_5.r T5_1.l suffix471 = some suffix480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_0.l T3_4.r T4_5.r T5_1.l ([0, 13, 13, 13, 13, 4608163628550719178, 4608155253171652002, 13, 4607601297013827298] ++ tail) = some tail from by
      intro tail
      rfl) suffix480
  | decide +kernel

theorem ok_root_4_5_1_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_0.l T3_4.r T4_5.r T5_1.r suffix480 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_0.l T3_4.r T4_5.r T5_1.r ([0, 13, 3416516885244799530, 3771817470749870402, 3646191669896153538, 13, 13, 13, 3452492905655634210, 13, 3344265777311304410, 3834472041506400770, 0, 13, 13, 21, 21, 13, 13, 21, 21, 13, 13, 21, 21, 13, 13, 13, 13, 21, 21, 21, 21, 13, 13, 21, 21, 13, 3452589662150101986, 21, 21, 13, 13, 21, 21, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 21, 21, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4465169503937750930, 4195815543058950242, 21, 21, 4005916691298240194, 3745473172718094186, 4555215108273800394, 4222881121288914362, 4599696950921177306, 4267503701499972002, 4608581562900817802, 4609531274306422874, 13, 3655066928912476322, 4608484393879946866, 0, 13, 13, 21, 21, 13, 13, 21, 21, 13, 13, 21, 21, 13, 13, 13, 13, 21, 21, 21, 21, 13, 4609417866274202014, 21, 13, 4609119486778856294, 21, 21, 13, 4608802235253776878, 21, 4608776378573963654] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_4_5_1_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_0.r T3_4.l T4_5.l T5_1.l suffix608 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_0.r T3_4.l T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_4_5_1_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_0.r T3_4.l T4_5.l T5_1.r suffix608 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_0.r T3_4.l T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_4_5_1_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_0.r T3_4.l T4_5.r T5_1.l suffix608 = some suffix622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_0.r T3_4.l T4_5.r T5_1.l ([0, 13, 13, 21, 13, 13, 13, 13, 4608269864414497130, 21, 21, 4607645243269433650, 4607707103440308266, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix622
  | decide +kernel

theorem ok_root_4_5_1_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_0.r T3_4.l T4_5.r T5_1.r suffix622 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_0.r T3_4.l T4_5.r T5_1.r ([0, 4095900722260413410, 4420054342063328114, 13, 3681886215807323182, 4194531313277045546, 4141059863442385890, 4473160754171604014, 4509818471497149766, 4608898746192214594, 21, 4608484986516830770, 4609338181551242050, 4608414961051633914, 4609109843524671962, 4608023848662579586, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_4_5_1_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_0.r T3_4.r T4_5.l T5_1.l suffix639 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_0.r T3_4.r T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_4_5_1_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_0.r T3_4.r T4_5.l T5_1.r suffix639 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_0.r T3_4.r T4_5.l T5_1.r ([1685838121818631586] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_4_5_1_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_0.r T3_4.r T4_5.r T5_1.l suffix640 = some suffix641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_0.r T3_4.r T4_5.r T5_1.l ([4608049038630128010] ++ tail) = some tail from by
      intro tail
      rfl) suffix641
  | decide +kernel

theorem ok_root_4_5_1_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_0.r T3_4.r T4_5.r T5_1.r suffix641 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_0.r T3_4.r T4_5.r T5_1.r ([0, 13, 3253938698275834818, 3951055458632403674, 0, 13, 13, 13, 3254044250369453126, 13, 13, 13, 13, 13, 1, 13, 3064708348334722334, 13, 13, 13, 13, 13, 3182188966914837798, 21, 21, 13, 13, 13, 3735542382815988514, 13, 13, 13, 3843716734810713430, 13, 13, 13, 3528016160570608750, 13, 13, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3960115434427944134, 13, 3406075923473525830, 4608049073496689178, 4474141519288744794, 4607996932170369154, 4608907129968986474, 3564519947798719026, 4607671064777115602, 4608774536217266330, 4607407967843051850, 4608234740314159698, 4607732749465373242] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_4_5_1_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_0.l T3_4.l T4_5.l T5_1.l suffix728 = some suffix732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_0.l T3_4.l T4_5.l T5_1.l ([0, 4607716690142250570, 4608512547422222090, 4608147312224491082] ++ tail) = some tail from by
      intro tail
      rfl) suffix732
  | decide +kernel

theorem ok_root_4_5_1_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_0.l T3_4.l T4_5.l T5_1.r suffix732 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_0.l T3_4.l T4_5.l T5_1.r ([4609233006325520514] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_4_5_1_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_0.l T3_4.l T4_5.r T5_1.l suffix733 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_0.l T3_4.l T4_5.r T5_1.l ([0, 4607883832930387306, 21, 21, 21, 4608182625231988058, 21, 4607769466599786058, 4608363082468210442, 21, 21, 4607866069054506610, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_4_5_1_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_0.l T3_4.l T4_5.r T5_1.r suffix746 = some suffix747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_0.l T3_4.l T4_5.r T5_1.r ([4609250504122964050] ++ tail) = some tail from by
      intro tail
      rfl) suffix747
  | decide +kernel

theorem ok_root_4_5_1_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_0.l T3_4.r T4_5.l T5_1.l suffix747 = some suffix747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_0.l T3_4.r T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix747
  | decide +kernel

theorem ok_root_4_5_1_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_0.l T3_4.r T4_5.l T5_1.r suffix747 = some suffix751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_0.l T3_4.r T4_5.l T5_1.r ([0, 4609162561123415466, 4258972531202987690, 4484771710133867602] ++ tail) = some tail from by
      intro tail
      rfl) suffix751
  | decide +kernel

theorem ok_root_4_5_1_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_0.l T3_4.r T4_5.r T5_1.l suffix751 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_0.l T3_4.r T4_5.r T5_1.l ([4608243536391317202] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_4_5_1_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_0.l T3_4.r T4_5.r T5_1.r suffix752 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_0.l T3_4.r T4_5.r T5_1.r ([0, 4609057286832358538, 4610121424915780906, 21, 21, 4609232792437899926, 4610516729859855030, 21, 4608494543217489418, 4555550738943579818, 4608398077962986754, 4609339122283787642, 4609901184172627074, 4608345061201650518, 4609505930630804302] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_4_5_1_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_0.r T3_4.l T4_5.l T5_1.l suffix767 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_0.r T3_4.l T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_4_5_1_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_0.r T3_4.l T4_5.l T5_1.r suffix767 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_0.r T3_4.l T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_4_5_1_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_0.r T3_4.l T4_5.r T5_1.l suffix767 = some suffix768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_0.r T3_4.l T4_5.r T5_1.l ([4607980409262745554] ++ tail) = some tail from by
      intro tail
      rfl) suffix768
  | decide +kernel

theorem ok_root_4_5_1_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_0.r T3_4.l T4_5.r T5_1.r suffix768 = some suffix769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_0.r T3_4.l T4_5.r T5_1.r ([4608943108926232698] ++ tail) = some tail from by
      intro tail
      rfl) suffix769
  | decide +kernel

theorem ok_root_4_5_1_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_0.r T3_4.r T4_5.l T5_1.l suffix769 = some suffix769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.r T2_0.r T3_4.r T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix769
  | decide +kernel

theorem ok_root_4_5_1_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_0.r T3_4.r T4_5.l T5_1.r suffix769 = some suffix769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.r T2_0.r T3_4.r T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix769
  | decide +kernel

theorem ok_root_4_5_1_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_0.r T3_4.r T4_5.r T5_1.l suffix769 = some suffix769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.r T2_0.r T3_4.r T4_5.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix769
  | decide +kernel

theorem ok_root_4_5_1_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_0.r T3_4.r T4_5.r T5_1.r suffix769 = some suffix773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.r T2_0.r T3_4.r T4_5.r T5_1.r ([0, 4607901330761090618, 4608767694274328258, 4608705855809443082] ++ tail) = some tail from by
      intro tail
      rfl) suffix773
  | decide +kernel

theorem ok_root_4_5_1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_4.v).add T4_5.v).add T5_1.v) T1_3 T2_0 T3_4 T4_5 T5_1 suffix345 = some suffix773 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_0 T3_4 T4_5 T5_1 suffix346 = some suffix773
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix728)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix608)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix446)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix385)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix367)
            · exact ok_root_4_5_1_b0
            · exact ok_root_4_5_1_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix416)
            · exact ok_root_4_5_1_b2
            · exact ok_root_4_5_1_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix471)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix449)
            · exact ok_root_4_5_1_b4
            · exact ok_root_4_5_1_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix480)
            · exact ok_root_4_5_1_b6
            · exact ok_root_4_5_1_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix639)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix608)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix608)
            · exact ok_root_4_5_1_b8
            · exact ok_root_4_5_1_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix622)
            · exact ok_root_4_5_1_b10
            · exact ok_root_4_5_1_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix640)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix639)
            · exact ok_root_4_5_1_b12
            · exact ok_root_4_5_1_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix641)
            · exact ok_root_4_5_1_b14
            · exact ok_root_4_5_1_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix767)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix747)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix733)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix732)
            · exact ok_root_4_5_1_b16
            · exact ok_root_4_5_1_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix746)
            · exact ok_root_4_5_1_b18
            · exact ok_root_4_5_1_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix751)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix747)
            · exact ok_root_4_5_1_b20
            · exact ok_root_4_5_1_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix752)
            · exact ok_root_4_5_1_b22
            · exact ok_root_4_5_1_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix769)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix767)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix767)
            · exact ok_root_4_5_1_b24
            · exact ok_root_4_5_1_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix768)
            · exact ok_root_4_5_1_b26
            · exact ok_root_4_5_1_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix769)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix769)
            · exact ok_root_4_5_1_b28
            · exact ok_root_4_5_1_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix769)
            · exact ok_root_4_5_1_b30
            · exact ok_root_4_5_1_b31

theorem ok_root_4_5_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.l T3_4.l T4_5.l T5_2.l suffix774 = some suffix775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.l T3_4.l T4_5.l T5_2.l ([4609830083653237354] ++ tail) = some tail from by
      intro tail
      rfl) suffix775
  | decide +kernel

theorem ok_root_4_5_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.l T3_4.l T4_5.l T5_2.r suffix775 = some suffix775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.l T3_4.l T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix775
  | decide +kernel

theorem ok_root_4_5_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.l T3_4.l T4_5.r T5_2.l suffix775 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.l T3_4.l T4_5.r T5_2.l ([3543745544566349114] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_4_5_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.l T3_4.l T4_5.r T5_2.r suffix776 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.l T3_4.l T4_5.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_4_5_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.l T3_4.r T4_5.l T5_2.l suffix776 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.l T3_4.r T4_5.l T5_2.l ([0, 3182743120993200882, 13, 13, 17, 2912544735729765322, 13, 3809328409826933282, 3273338481720633626, 17, 2823101664713235066] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_4_5_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.l T3_4.r T4_5.l T5_2.r suffix787 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.l T3_4.r T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_4_5_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.l T3_4.r T4_5.r T5_2.l suffix787 = some suffix908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.l T3_4.r T4_5.r T5_2.l ([0, 3398889514551257778, 3664645872653904482, 3137645551993227810, 17, 3407914305866590626, 17, 3290706366630341490, 3673433169742293810, 3863336419352669302, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2795992104719592386, 0, 13, 2975709478435646458, 3425488899142679178, 3520693411330788146, 13, 13, 13, 3344793541522021010, 13, 2606379124870671622, 3191152185168640850, 3227884669004115006, 13, 13, 13, 3029436014741359506, 13, 3390678360712670034, 21, 4160811625989081506, 13, 3147088157114583666, 3772274866815809650, 3935297256133675218, 13, 2913358373214448910, 3754313244796938794, 3980773056730549090, 13, 2660681805541338098, 4547329410060797594, 3565905330026474042, 3318427253110352738, 4187560409404709178, 4610951627783972874, 3647119658321356810, 17, 4151672349799327330, 17, 4259486062398970538, 4610437322982021450, 4385983602924460570, 3484875722861873490, 3202055416070699506, 0, 4439832356527458266, 17, 21, 21, 13, 17, 21, 4611409865600492746, 4043410036889696762, 3220070719987694106, 4610235493418321586, 4512604001203902266, 13, 3084962117406161282, 4609979883154728346, 4611673783110710722, 21, 17, 21, 21, 4610742073015578998, 17, 21, 21, 3610482037187679610, 5, 21, 21, 3898755982129369950, 2912930050556827098, 4609876379499770158, 3890237832450544358, 3945149448505866362] ++ tail) = some tail from by
      intro tail
      rfl) suffix908
  | decide +kernel

theorem ok_root_4_5_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.l T3_4.r T4_5.r T5_2.r suffix908 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.l T3_4.r T4_5.r T5_2.r ([2688646590222437214] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_4_5_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.r T3_4.l T4_5.l T5_2.l suffix909 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.r T3_4.l T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_4_5_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.r T3_4.l T4_5.l T5_2.r suffix909 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.r T3_4.l T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_4_5_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.r T3_4.l T4_5.r T5_2.l suffix909 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.r T3_4.l T4_5.r T5_2.l ([4609619501272185586] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_4_5_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.r T3_4.l T4_5.r T5_2.r suffix910 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.l.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.r T3_4.l T4_5.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_4_5_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.r T3_4.r T4_5.l T5_2.l suffix910 = some suffix911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.l.v).add T5_2.l.v) T1_3.l T2_0.r T3_4.r T4_5.l T5_2.l ([1596637297896706046] ++ tail) = some tail from by
      intro tail
      rfl) suffix911
  | decide +kernel

theorem ok_root_4_5_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.r T3_4.r T4_5.l T5_2.r suffix911 = some suffix911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.l.v).add T5_2.r.v) T1_3.l T2_0.r T3_4.r T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix911
  | decide +kernel

theorem ok_root_4_5_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.r T3_4.r T4_5.r T5_2.l suffix911 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.r.v).add T5_2.l.v) T1_3.l T2_0.r T3_4.r T4_5.r T5_2.l ([0, 3146468033486744750, 3754225284352289886, 4061521191319060158, 2606018486251555862, 2219760051178139070, 0, 13, 2155992774152138342, 2920777878111956030, 2849494339676540310, 13, 13, 13, 2632996102536473798, 13, 1624515267711299582, 2632353988224003406, 2408027227349561158, 13, 13, 13, 2173479407340596806, 13, 2228925579553517470, 3461341774900267914, 3548436289014771142, 13, 1985124269752634878, 715, 715, 13, 1561918525005340670, 3861564377958227966, 2814059648851173374, 13, 1192350221814018046, 715, 715, 0, 1814770687216734206, 2679505907000946414, 1517330449823641598, 2418164723655749398, 17, 2066788020691062782, 1008046044683554814, 1715260590179127294, 1472674510620221054, 5, 2841768608102038574, 1580760116457299462, 2616588206103911446, 17, 2255966809427549462, 693542550924967934, 1814939029183929934, 5, 4032929492095790758, 0, 2325880515487993478, 1966402103339266046, 13, 13, 2145534220488846806, 1668882744054501374, 1, 13, 1380380136114810878, 13, 2703989370768699302, 2128866745145073662, 13, 791139047766536190, 2343437518040772134, 1687144035142025214, 2289289336599031806, 1919628682974916606, 1326425645286858750, 2687598391814594558, 5, 4609866049800788586, 3219075384574442330, 5, 0, 3245952172881353910, 2408675712597760730, 4609927699543889994, 3503041771389065410, 2777014535655205714, 2120691052003203906, 4609513467758036786, 715, 2263464776489245966, 3942823720661293658, 2795374458943052202, 13, 1516562773666962410, 4257326649290685042, 715, 2902994932694259490, 3943106775934309506, 5, 2884883537251538482, 2354066088846694218, 4330196270422430246, 3146611885395154202, 3307773910790968890, 2281067184924923874, 3397555529797604610, 2668869788461176458, 3363376728423537026, 5, 3879632373922405066, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

theorem ok_root_4_5_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.r T3_4.r T4_5.r T5_2.r suffix1026 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_0.r.v).add T3_4.r.v).add T4_5.r.v).add T5_2.r.v) T1_3.l T2_0.r T3_4.r T4_5.r T5_2.r ([3538893727701408658] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_4_5_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.r T2_0.l T3_4.l T4_5.l T5_2.l suffix1027 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.r T2_0.l T3_4.l T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_4_5_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_2.r.v) T1_3.r T2_0.l T3_4.l T4_5.l T5_2.r suffix1027 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.l.v).add T5_2.r.v) T1_3.r T2_0.l T3_4.l T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_4_5_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_2.l.v) T1_3.r T2_0.l T3_4.l T4_5.r T5_2.l suffix1027 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_2.l.v) T1_3.r T2_0.l T3_4.l T4_5.r T5_2.l ([4609549571100809554] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_4_5_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_2.r.v) T1_3.r T2_0.l T3_4.l T4_5.r T5_2.r suffix1028 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.l.v).add T4_5.r.v).add T5_2.r.v) T1_3.r T2_0.l T3_4.l T4_5.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_4_5_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_2.l.v) T1_3.r T2_0.l T3_4.r T4_5.l T5_2.l suffix1028 = some suffix1029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_2.l.v) T1_3.r T2_0.l T3_4.r T4_5.l T5_2.l ([4448378166385317930] ++ tail) = some tail from by
      intro tail
      rfl) suffix1029
  | decide +kernel

theorem ok_root_4_5_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_2.r.v) T1_3.r T2_0.l T3_4.r T4_5.l T5_2.r suffix1029 = some suffix1029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.l.v).add T5_2.r.v) T1_3.r T2_0.l T3_4.r T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1029
  | decide +kernel

theorem ok_root_4_5_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_2.l.v) T1_3.r T2_0.l T3_4.r T4_5.r T5_2.l suffix1029 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_2.l.v) T1_3.r T2_0.l T3_4.r T4_5.r T5_2.l ([0, 4133351458781271674, 21, 4188080238917325842, 5, 21, 4339923752004359794, 3592875557970253378, 4412495574356464598, 3512040106686944714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_4_5_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_2.r.v) T1_3.r T2_0.l T3_4.r T4_5.r T5_2.r suffix1039 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.l.v).add T3_4.r.v).add T4_5.r.v).add T5_2.r.v) T1_3.r T2_0.l T3_4.r T4_5.r T5_2.r ([4133161960529205410] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_4_5_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.r T2_0.r T3_4.l T4_5.l T5_2.l suffix1040 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_0.r.v).add T3_4.l.v).add T4_5.l.v).add T5_2.l.v) T1_3.r T2_0.r T3_4.l T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_00
