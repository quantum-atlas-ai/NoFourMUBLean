import MUB6Joint.FirstArithmetic.Parts.Slab09_02.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_2_10 : run_root_2 T4_10 suffix3046 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix3046 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix122 = some suffix3046 := by
  have h12 : allH [] run_root_2 suffix3046 = some suffix3046 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_2.v).add T3_3.v).add v.v) T1_9 T2_2 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix3046 = some suffix3047 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([7835850804799398] ++ tail) = some tail from by
      intro tail
      rfl) suffix3047
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix3047 = some suffix3049 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3049
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix3049 = some suffix3049 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3049
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix3049 = some suffix3049 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3049
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix3049 = some suffix3051 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([1487779977322502570, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3051
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix3051 = some suffix3295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 17, 0, 7964886411344690, 8237642571168002, 5, 1335985996566624362, 2542466714663072874, 0, 7134600873851634, 0, 7786117913429738, 7829088160340594, 21, 7974446924503362, 6344765196027598, 232999715543365866, 7116794564450618, 44257549607761522, 321741209937638450, 6775203065229998, 0, 21, 9, 294363885801138002, 1442506762551170986, 9, 0, 9, 1210298427368010566, 1290449518519632662, 9, 0, 9, 9, 9, 9, 1504629924370053498, 0, 5, 6457258485341154, 439981060403493330, 0, 5, 5, 21, 5, 6915072160405882, 125041391234447314, 5306868821432786, 5, 21, 5, 501326580082015390, 5, 17, 5, 915508032266304186, 5, 5, 330348443060926106, 5, 807499532056131962, 1218830928478992186, 0, 368134204103325546, 6923495166097362, 440293176490587690, 2319, 5, 6713046256628978, 5, 6775048496804558, 728378082401916426, 142074966941005178, 782566568096691322, 2351, 5, 222876775091221166, 764258179235181198, 457126017991749750, 5, 1131723983876520426, 1326829590156408770, 2351, 5, 17, 5, 1172152026021229714, 5, 1550567236530337746, 1642063800389596730, 2351, 5, 1370380057230439602, 5, 1604488571232711254, 5, 1388127059527594734, 5, 1856228370778421794, 5, 5, 17, 5, 0, 5, 17, 5, 2945360642732661402, 5, 5, 5, 17, 5, 3350684283286026330, 5, 17, 5, 2810446435458217138, 5, 17, 5, 17, 5, 17, 5, 2675145327928857582, 0, 175648158069685106, 17, 0, 284217987637332154, 554285312166069938, 2017726981404055562, 563591630123729734, 1077229333147559602, 2351, 2278830189923071634, 9, 1234917781815050798, 9, 17, 1170942924015160310, 17, 17, 17, 2351, 17, 17, 2341879871231763462, 17, 17, 2026627734099141642, 17, 17, 17, 1756973911276254150, 2765215835587229386, 17, 0, 5, 1820232978442221170, 2029214738616939610, 0, 1133614088081708258, 9, 1151826398835364574, 1870204557983687914, 9, 9, 1097498043348939030, 1159705014524440582, 9, 9, 1534531212242981326, 9, 1435215170266673158, 9, 5, 1946954072233866698, 1939292416796259514, 2648121592919049866, 5, 1730711776250557198, 5, 2009873844428337238, 13, 2289341744325587966, 2200483465818796894, 2712618914705043710, 9, 5, 2352375942736482310, 5, 2450624685323079686, 2693878692928058482, 3342511989773955126, 3027252451690680326, 17, 5, 3422762558916917190, 5, 3224584353996214846, 3922641248723685982, 3589375786701238518, 0, 17, 0, 9, 9, 1712187793425598242, 9, 9, 9, 9, 9, 9, 9, 9, 17, 2296841826816637198, 17, 17, 2639117232275792414, 17, 17, 3287634827140252398, 17, 9, 9, 9, 17, 2810253867565671006, 9, 3481289508180460166, 9, 9, 17, 17, 3580368853607572634, 17, 3188555686186938558, 3197563134330725442] ++ tail) = some tail from by
      intro tail
      rfl) suffix3295
  | decide +kernel

noncomputable def run_root_3_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_3.v).add T4_6.v).add v.v) T1_9 T2_2 T3_3 T4_6 v

theorem ok_root_3_6_0 : run_root_3_6 T5_0 suffix3295 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_0 ([0, 3387541964172825778, 3451749069863523410, 3305650551447258842, 3460026750435464762, 3931650590866990218, 4427962021451371278, 3724484904786895670, 4184521351028580414] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_3_6_1 : run_root_3_6 T5_1 suffix3304 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_3_6_2 : run_root_3_6 T5_2 suffix3304 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_3_6_3 : run_root_3_6 T5_3 suffix3304 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_3_6_4 : run_root_3_6 T5_4 suffix3304 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_3_6_5 : run_root_3_6 T5_5 suffix3304 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_3_6_6 : run_root_3_6 T5_6 suffix3304 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_3_6_7 : run_root_3_6 T5_7 suffix3304 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_3_6_8 : run_root_3_6 T5_8 suffix3304 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_3_6_9 : run_root_3_6 T5_9 suffix3304 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_3_6_10 : run_root_3_6 T5_10 suffix3304 = some suffix3309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_10 ([0, 648048917233005294, 1975735612333880506, 2840714330477433182, 3200371715653406726] ++ tail) = some tail from by
      intro tail
      rfl) suffix3309
  | decide +kernel

theorem ok_root_3_6_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_3.l T4_6.l T5_11.l suffix3310 = some suffix3395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_3.l T4_6.l T5_11.l ([0, 21, 8090081430955138, 8221085211817906, 0, 21, 21, 21, 21, 21, 21, 8212233879754226, 21, 8353138787898706, 7734114009130354, 21, 21, 21, 21, 8582222856042002, 0, 21, 21, 21, 21, 21, 21, 8511640118301946, 7905912541422858, 8678937491363058, 8117293408380170, 21, 21, 21, 21, 278805928193553182, 0, 8388246575928262, 21, 8520325401768718, 8055051920982798, 8625479572820374, 9, 1, 323342098866954574, 8440632091194350, 7733702367699942, 8634335065862894, 7931949451207334, 8159676956627478, 21, 8309399499755774, 7646471724671094, 8748075036045590, 359058273806860734, 161993908224217094, 458309333020123214, 251415475202584582, 403804488612184070, 1, 755094304445939718, 648515308117307422, 0, 8661200287040150, 8213587720094342, 8389707039769190, 350531028556841102, 8845634471162422, 8187388243657150, 81061781307683366, 8478019880616278, 1, 160883465786220550, 1, 278113618659663878, 450189469102272518, 719615185998086150, 1, 899900191797125126, 1, 971320051886481414, 1, 1, 655540586957557766, 1335795618599886854] ++ tail) = some tail from by
      intro tail
      rfl) suffix3395
  | decide +kernel

theorem ok_root_3_6_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_3.l T4_6.l T5_11.r suffix3395 = some suffix3446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_3.l T4_6.l T5_11.r ([0, 7558845917660546, 6363594063050674, 7357466221799386, 0, 21, 21, 9, 799911042964914822, 9, 330842198391727186, 1370220186238096922, 412021899239056142, 1667673265579595226, 21, 21, 13, 1015441744648012590, 9, 1164166502079005174, 1928873248251360322, 925273196941271390, 9, 1060478277792858158, 1703719655263130230, 1640295426467206754, 0, 205656374297846478, 124820665970414182, 863093632546234854, 1389215280785462078, 890291444228329846, 709426892126458582, 1875023566098413018, 1087887589988086686, 13, 574195758188290142, 13, 13, 13, 1290417306262671582, 2136232344829654114, 1497759137147621590, 2289521857642345658, 1263263586497142790, 1902053960450937494, 1407519700846731270, 13, 2136346693632030138, 744549597160300550, 1461202573751894038] ++ tail) = some tail from by
      intro tail
      rfl) suffix3446
  | decide +kernel

theorem ok_root_3_6_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_3.l T4_6.r T5_11.l suffix3446 = some suffix3449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_3.l T4_6.r T5_11.l ([0, 8513790704616930, 1355072745445744646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3449
  | decide +kernel

theorem ok_root_3_6_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_3.l T4_6.r T5_11.r suffix3449 = some suffix3455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_3.l T4_6.r T5_11.r ([0, 476040153959360370, 1966370991374979966, 13, 2200822054226629834, 1785883958829416710] ++ tail) = some tail from by
      intro tail
      rfl) suffix3455
  | decide +kernel

theorem ok_root_3_6_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_3.r T4_6.l T5_11.l suffix3455 = some suffix3455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_3.r T4_6.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3455
  | decide +kernel

theorem ok_root_3_6_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_3.r T4_6.l T5_11.r suffix3455 = some suffix3455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_3.r T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3455
  | decide +kernel

theorem ok_root_3_6_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_3.r T4_6.r T5_11.l suffix3455 = some suffix3455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_3.r T4_6.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3455
  | decide +kernel

theorem ok_root_3_6_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_3.r T4_6.r T5_11.r suffix3455 = some suffix3455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_3.r T4_6.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3455
  | decide +kernel

theorem ok_root_3_6_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_3.l T4_6.l T5_11.l suffix3455 = some suffix3473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_3.l T4_6.l T5_11.l ([0, 1, 1592943472332283910, 1, 0, 1, 1, 1408397433291112454, 17, 1, 1, 1, 1, 1, 1, 1, 2758518289480343558, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3473
  | decide +kernel

theorem ok_root_3_6_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_3.l T4_6.l T5_11.r suffix3473 = some suffix3500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.l.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_3.l T4_6.l T5_11.r ([0, 0, 9, 9, 9, 9, 9, 1632593240451842342, 9, 9, 9, 1533417416063524870, 9, 9, 9, 9, 9, 9, 2810967197995053926, 1489608534974418950, 3153861134138741422, 2271242743481204742, 2550923471343067142, 9, 9, 3298573301069299718, 3842704980356157446] ++ tail) = some tail from by
      intro tail
      rfl) suffix3500
  | decide +kernel

theorem ok_root_3_6_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_3.l T4_6.r T5_11.l suffix3500 = some suffix3502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.l.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_3.l T4_6.r T5_11.l ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3502
  | decide +kernel

theorem ok_root_3_6_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_3.l T4_6.r T5_11.r suffix3502 = some suffix3508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.l.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_3.l T4_6.r T5_11.r ([0, 3119010866948059142, 5, 1, 1, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3508
  | decide +kernel

theorem ok_root_3_6_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_3.r T4_6.l T5_11.l suffix3508 = some suffix3508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.r.v).add T4_6.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_3.r T4_6.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3508
  | decide +kernel

theorem ok_root_3_6_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_3.r T4_6.l T5_11.r suffix3508 = some suffix3508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.r.v).add T4_6.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_3.r T4_6.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3508
  | decide +kernel

theorem ok_root_3_6_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_3.r T4_6.r T5_11.l suffix3508 = some suffix3508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.r.v).add T4_6.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_3.r T4_6.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3508
  | decide +kernel

theorem ok_root_3_6_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_3.r T4_6.r T5_11.r suffix3508 = some suffix3508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.r.v).add T4_6.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_3.r T4_6.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3508
  | decide +kernel

theorem ok_root_3_6_11_b16_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.l T5_11.l.l suffix3509 = some suffix3510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.l T5_11.l.l ([683360690341148706] ++ tail) = some tail from by
      intro tail
      rfl) suffix3510
  | decide +kernel

theorem ok_root_3_6_11_b16_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.l T5_11.l.r suffix3510 = some suffix3543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.l T5_11.l.r ([0, 7983457271412890, 21, 8133209669621794, 7206647842928842, 5, 21, 21, 21, 152203949682718434, 2319, 2335, 2335, 160917042805863578, 6881150684926994, 161062410151523238, 7022334715589310, 5, 627383998519180334, 908215597827881394, 753494352155622406, 5, 492293946467153842, 5, 555371334683588290, 2335, 2335, 2335, 2335, 5, 906475561851811122, 1088140016539923746, 1032577068300235670] ++ tail) = some tail from by
      intro tail
      rfl) suffix3543
  | decide +kernel

theorem ok_root_3_6_11_b16_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.r T5_11.l.l suffix3543 = some suffix3544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.r T5_11.l.l ([935892805111248482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3544
  | decide +kernel

theorem ok_root_3_6_11_b16_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.r T5_11.l.r suffix3544 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.r T5_11.l.r ([0, 8318159249283058, 7400582385023138, 8520718110930970, 7647314821613826, 21, 21, 13, 107652197591807362, 2335, 8960273947800922, 2335, 125236155024143078, 7216325260046782, 26429882363802206, 7463096514924870, 971433409949727146, 1397887511257381594, 9, 1785452191678171770, 800059525552928402, 582472826787722786, 809234142200854146, 1060179893976209050, 2335, 2335, 1444597423874766746, 2335, 1142324232730965122, 1253394874187436694, 1183050452242002978, 1677102674726777774] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_3_6_11_b16_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.l T5_11.l.l suffix3576 = some suffix3577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.l T5_11.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3577
  | decide +kernel

theorem ok_root_3_6_11_b16_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.l T5_11.l.r suffix3577 = some suffix3578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.l T5_11.l.r ([528701216457225134] ++ tail) = some tail from by
      intro tail
      rfl) suffix3578
  | decide +kernel

theorem ok_root_3_6_11_b16_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.r T5_11.l.l suffix3578 = some suffix3579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.r T5_11.l.l ([1016347121017680558] ++ tail) = some tail from by
      intro tail
      rfl) suffix3579
  | decide +kernel

theorem ok_root_3_6_11_b16_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.r T5_11.l.r suffix3579 = some suffix3580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.r T5_11.l.r ([745244580487532678] ++ tail) = some tail from by
      intro tail
      rfl) suffix3580
  | decide +kernel

theorem ok_root_3_6_11_b16_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.r T3_3.l.l T4_6.l.l T5_11.l.l suffix3580 = some suffix3581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.r T3_3.l.l T4_6.l.l T5_11.l.l ([1570349734688715954] ++ tail) = some tail from by
      intro tail
      rfl) suffix3581
  | decide +kernel

theorem ok_root_3_6_11_b16_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.r T3_3.l.l T4_6.l.l T5_11.l.r suffix3581 = some suffix3614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.r T3_3.l.l T4_6.l.l T5_11.l.r ([0, 494503721040868586, 2319, 2335, 2331, 485176104609379014, 6881125666173014, 512360661955637630, 511407823967850502, 872805892548981478, 2331, 945109983282852166, 2331, 836447955194999030, 970624808485474310, 1007664210697342982, 1335513461390532614, 2335, 2335, 2335, 2335, 5, 1379265450646434398, 1425901081157694262, 2335, 2339, 2339, 2335, 2331, 1632943115440485038, 2351, 1777172918896161086, 2351] ++ tail) = some tail from by
      intro tail
      rfl) suffix3614
  | decide +kernel

theorem ok_root_3_6_11_b16_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.r T3_3.l.l T4_6.l.r T5_11.l.l suffix3614 = some suffix3615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.r T3_3.l.l T4_6.l.r T5_11.l.l ([1985117006394814918] ++ tail) = some tail from by
      intro tail
      rfl) suffix3615
  | decide +kernel

theorem ok_root_3_6_11_b16_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.r T3_3.l.l T4_6.l.r T5_11.l.r suffix3615 = some suffix3648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.r T3_3.l.l T4_6.l.r T5_11.l.r ([0, 2335, 2331, 558443237732110910, 2335, 494575202265460822, 844806438079430662, 575807387361693702, 1025117844975353862, 1053469310753599494, 2331, 1256254804032303110, 2331, 1219351285811695622, 1569797647884812294, 1, 1723043403633475590, 2335, 2335, 2335, 2335, 1525130098347340342, 2335, 1606415102834110814, 2335, 2335, 2331, 2343, 2335, 1921437932426571782, 2335, 2092680588933386246, 2335] ++ tail) = some tail from by
      intro tail
      rfl) suffix3648
  | decide +kernel

theorem ok_root_3_6_11_b16_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.r T3_3.l.r T4_6.l.l T5_11.l.l suffix3648 = some suffix3649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.r T3_3.l.r T4_6.l.l T5_11.l.l ([1668840649408901502] ++ tail) = some tail from by
      intro tail
      rfl) suffix3649
  | decide +kernel

theorem ok_root_3_6_11_b16_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.r T3_3.l.r T4_6.l.l T5_11.l.r suffix3649 = some suffix3650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.r T3_3.l.r T4_6.l.l T5_11.l.r ([1919900068248940550] ++ tail) = some tail from by
      intro tail
      rfl) suffix3650
  | decide +kernel

theorem ok_root_3_6_11_b16_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.r T3_3.l.r T4_6.l.r T5_11.l.l suffix3650 = some suffix3651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.l T2_2.l.r T3_3.l.r T4_6.l.r T5_11.l.l ([2029357953277652998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3651
  | decide +kernel

theorem ok_root_3_6_11_b16_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.r T3_3.l.r T4_6.l.r T5_11.l.r suffix3651 = some suffix3652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.l T2_2.l.r T3_3.l.r T4_6.l.r T5_11.l.r ([2352773779755581446] ++ tail) = some tail from by
      intro tail
      rfl) suffix3652
  | decide +kernel

theorem ok_root_3_6_11_b16_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.l T3_3.l.l T4_6.l.l T5_11.l.l suffix3652 = some suffix3653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.l T3_3.l.l T4_6.l.l T5_11.l.l ([1884951402040522874] ++ tail) = some tail from by
      intro tail
      rfl) suffix3653
  | decide +kernel

theorem ok_root_3_6_11_b16_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.l T3_3.l.l T4_6.l.l T5_11.l.r suffix3653 = some suffix3674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.l T3_3.l.l T4_6.l.l T5_11.l.r ([0, 5, 2378409359315631326, 5, 2612975038226332570, 5, 5, 5, 2927347170912525250, 2325996464888609178, 3126042464082885218, 5, 5, 5, 2747204255759595074, 5, 17, 5, 3643842007596296890, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3674
  | decide +kernel

theorem ok_root_3_6_11_b16_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.l T3_3.l.l T4_6.l.r T5_11.l.l suffix3674 = some suffix3675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.l T3_3.l.l T4_6.l.r T5_11.l.l ([2290478416555546418] ++ tail) = some tail from by
      intro tail
      rfl) suffix3675
  | decide +kernel

theorem ok_root_3_6_11_b16_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.l T3_3.l.l T4_6.l.r T5_11.l.r suffix3675 = some suffix3697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.l T3_3.l.l T4_6.l.r T5_11.l.r ([0, 9, 9, 9, 5, 2450635251646888034, 9, 2542257628604176706, 3216536840893589946, 9, 9, 2181846857313941018, 2999775579726058994, 9, 3090322561170343514, 9, 9, 9, 5, 3697666026648832010, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3697
  | decide +kernel

theorem ok_root_3_6_11_b16_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.l T3_3.l.r T4_6.l.l T5_11.l.l suffix3697 = some suffix3697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.l T3_3.l.r T4_6.l.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3697
  | decide +kernel

theorem ok_root_3_6_11_b16_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.l T3_3.l.r T4_6.l.l T5_11.l.r suffix3697 = some suffix3698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.l T3_3.l.r T4_6.l.l T5_11.l.r ([2279295641634993170] ++ tail) = some tail from by
      intro tail
      rfl) suffix3698
  | decide +kernel

theorem ok_root_3_6_11_b16_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.l T3_3.l.r T4_6.l.r T5_11.l.l suffix3698 = some suffix3699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.l T3_3.l.r T4_6.l.r T5_11.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3699
  | decide +kernel

theorem ok_root_3_6_11_b16_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.l T3_3.l.r T4_6.l.r T5_11.l.r suffix3699 = some suffix3700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.l T3_3.l.r T4_6.l.r T5_11.l.r ([2685086556208386678] ++ tail) = some tail from by
      intro tail
      rfl) suffix3700
  | decide +kernel

theorem ok_root_3_6_11_b16_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.r T3_3.l.l T4_6.l.l T5_11.l.l suffix3700 = some suffix3701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.r T3_3.l.l T4_6.l.l T5_11.l.l ([2569287259228468698] ++ tail) = some tail from by
      intro tail
      rfl) suffix3701
  | decide +kernel

theorem ok_root_3_6_11_b16_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.r T3_3.l.l T4_6.l.l T5_11.l.r suffix3701 = some suffix3734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.r T3_3.l.l T4_6.l.l T5_11.l.r ([0, 2416006374480672882, 3404728500064246098, 2695265066026006466, 2335, 5, 2846282611028858106, 5, 3251607242788287390, 2704236562010339010, 2339, 3028531232720811450, 2339, 5, 3269620744568386190, 2641116653475066646, 3715477781626974406, 5, 3895621022370585170, 3464651049975576922, 4129914155248216506, 5, 5, 5, 3805549721623320274, 5, 4138815205024045282, 3977894015440771018, 4481089257379596338, 5, 3751505929727956498, 5, 4066758354325853482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3734
  | decide +kernel

theorem ok_root_3_6_11_b16_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.r T3_3.l.l T4_6.l.r T5_11.l.l suffix3734 = some suffix3735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.r T3_3.l.l T4_6.l.r T5_11.l.l ([3100985423384540094] ++ tail) = some tail from by
      intro tail
      rfl) suffix3735
  | decide +kernel

theorem ok_root_3_6_11_b16_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.r T3_3.l.l T4_6.l.r T5_11.l.r suffix3735 = some suffix3768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.r T3_3.l.l T4_6.l.r T5_11.l.r ([0, 3019603789985314634, 2335, 3091776162728638322, 2335, 2551115527154037766, 3544579193695474454, 2794424667996156782, 3554114158363223022, 3424936312501695698, 2335, 3708786697706345650, 2335, 2902396143876960734, 2335, 3208755670983635142, 4067436555389419758, 9, 4076266947114182978, 9, 9, 5, 4120802158967727698, 9, 4139159733777606258, 3960100000292632426, 4607419075841820626, 9, 4481705443175163858, 3860774896179082206, 4400025198811595906, 4050067204228199366, 4607349463171359842] ++ tail) = some tail from by
      intro tail
      rfl) suffix3768
  | decide +kernel

theorem ok_root_3_6_11_b16_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.r T3_3.l.r T4_6.l.l T5_11.l.l suffix3768 = some suffix3769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.r T3_3.l.r T4_6.l.l T5_11.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3769
  | decide +kernel

theorem ok_root_3_6_11_b16_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.r T3_3.l.r T4_6.l.l T5_11.l.r suffix3769 = some suffix3770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.r T3_3.l.r T4_6.l.l T5_11.l.r ([3260614236736245846] ++ tail) = some tail from by
      intro tail
      rfl) suffix3770
  | decide +kernel

theorem ok_root_3_6_11_b16_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.r T3_3.l.r T4_6.l.r T5_11.l.l suffix3770 = some suffix3771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.l.v) T1_9.r.r T2_2.l.r T3_3.l.r T4_6.l.r T5_11.l.l ([2929330519244009510] ++ tail) = some tail from by
      intro tail
      rfl) suffix3771
  | decide +kernel

theorem ok_root_3_6_11_b16_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.r T3_3.l.r T4_6.l.r T5_11.l.r suffix3771 = some suffix3801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.l.r.v) T1_9.r.r T2_2.l.r T3_3.l.r T4_6.l.r T5_11.l.r ([0, 5, 2873780336183496710, 2334978599808921806, 2973272952678723830, 5, 5, 2496159364498411526, 2506018156858748934, 3045347512558948358, 2641249557043392518, 3189647650256191494, 5, 2604306796049903622, 1, 2694528468031225862, 5, 3697463975130370902, 5, 3742825538305024918, 5, 5, 5, 3976687057886179710, 3671677210336424006, 4076030338381275542, 5, 5, 5, 3499842111076827142] ++ tail) = some tail from by
      intro tail
      rfl) suffix3801
  | decide +kernel

theorem ok_root_3_6_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_3.l.v).add T4_6.l.v).add T5_11.l.v) T1_9.r T2_2.l T3_3.l T4_6.l T5_11.l suffix3508 = some suffix3801 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_9.r T2_2.l T3_3.l T4_6.l T5_11.l suffix3509 = some suffix3801
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3652)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3580)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3576)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3543)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3510)
            · exact ok_root_3_6_11_b16_b0
            · exact ok_root_3_6_11_b16_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3544)
            · exact ok_root_3_6_11_b16_b2
            · exact ok_root_3_6_11_b16_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3578)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3577)
            · exact ok_root_3_6_11_b16_b4
            · exact ok_root_3_6_11_b16_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3579)
            · exact ok_root_3_6_11_b16_b6
            · exact ok_root_3_6_11_b16_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3648)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3614)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3581)
            · exact ok_root_3_6_11_b16_b8
            · exact ok_root_3_6_11_b16_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3615)
            · exact ok_root_3_6_11_b16_b10
            · exact ok_root_3_6_11_b16_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3650)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3649)
            · exact ok_root_3_6_11_b16_b12
            · exact ok_root_3_6_11_b16_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3651)
            · exact ok_root_3_6_11_b16_b14
            · exact ok_root_3_6_11_b16_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3700)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3697)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3674)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3653)
            · exact ok_root_3_6_11_b16_b16
            · exact ok_root_3_6_11_b16_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3675)
            · exact ok_root_3_6_11_b16_b18
            · exact ok_root_3_6_11_b16_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3698)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3697)
            · exact ok_root_3_6_11_b16_b20
            · exact ok_root_3_6_11_b16_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3699)
            · exact ok_root_3_6_11_b16_b22
            · exact ok_root_3_6_11_b16_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3768)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3734)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3701)
            · exact ok_root_3_6_11_b16_b24
            · exact ok_root_3_6_11_b16_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3735)
            · exact ok_root_3_6_11_b16_b26
            · exact ok_root_3_6_11_b16_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3770)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3769)
            · exact ok_root_3_6_11_b16_b28
            · exact ok_root_3_6_11_b16_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3771)
            · exact ok_root_3_6_11_b16_b30
            · exact ok_root_3_6_11_b16_b31

theorem ok_root_3_6_11_b17_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.l T5_11.r.l suffix3802 = some suffix3822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.l T5_11.r.l ([0, 21, 21, 5343040842095238, 2009141993964374154, 2335, 2207564260115994666, 21, 21, 13, 1864498987342777242, 2171192414069336746, 21, 468382424975363326, 17, 2335, 2936663614013221098, 1927611007382251106, 2198257993305466362, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3822
  | decide +kernel

theorem ok_root_3_6_11_b17_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.l T5_11.r.r suffix3822 = some suffix3823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.l T5_11.r.r ([2071928505646885130] ++ tail) = some tail from by
      intro tail
      rfl) suffix3823
  | decide +kernel

theorem ok_root_3_6_11_b17_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.r T5_11.r.l suffix3823 = some suffix3848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.r T5_11.r.l ([0, 13, 13, 13, 2335, 13, 2308099204928505858, 13, 13, 13, 13, 2369711437290203706, 13, 13, 13, 13, 13, 2335, 3017992289911916738, 1191131729094556014, 13, 2369729030436906490, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3848
  | decide +kernel

theorem ok_root_3_6_11_b17_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.r T5_11.r.r suffix3848 = some suffix3849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_3.l.l T4_6.l.r T5_11.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3849
  | decide +kernel

theorem ok_root_3_6_11_b17_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.l T5_11.r.l suffix3849 = some suffix3850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.l T5_11.r.l ([1139964857885369482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3850
  | decide +kernel

theorem ok_root_3_6_11_b17_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.l T5_11.r.r suffix3850 = some suffix3850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.l T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3850
  | decide +kernel

theorem ok_root_3_6_11_b17_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.r T5_11.r.l suffix3850 = some suffix3851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.r T5_11.r.l ([1694703657891071010] ++ tail) = some tail from by
      intro tail
      rfl) suffix3851
  | decide +kernel

theorem ok_root_3_6_11_b17_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.r T5_11.r.r suffix3851 = some suffix3851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_6.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.l T3_3.l.r T4_6.l.r T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3851
  | decide +kernel

theorem ok_root_3_6_11_b17_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.r T3_3.l.l T4_6.l.l T5_11.r.l suffix3851 = some suffix3884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.l.r T3_3.l.l T4_6.l.l T5_11.r.l ([0, 2319, 2288312394621794130, 2319, 2477753849772562162, 951077557755937270, 2027200373488690506, 1424320555978252822, 2207599445041972498, 2319, 2540452401468126698, 2319, 2720913045605488034, 1487146316162269246, 2261334777855706094, 1829679552580640774, 2441760237658686406, 2319, 3044442090727671890, 2319, 3161808411261159402, 2314858951539483762, 17, 2058180207725416454, 2873657200265774618, 2319, 3242600388700989242, 2319, 3377928417093514954, 2666139585446412918, 2972384540210119994, 2351, 3071780399749555450] ++ tail) = some tail from by
      intro tail
      rfl) suffix3884
  | decide +kernel

theorem ok_root_3_6_11_b17_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.r T3_3.l.l T4_6.l.l T5_11.r.r suffix3884 = some suffix3885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_6.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.l.r T3_3.l.l T4_6.l.l T5_11.r.r ([3053449290552821306] ++ tail) = some tail from by
      intro tail
      rfl) suffix3885
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_02
