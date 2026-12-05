import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_01.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_3_5 : run_root_4_3 T5_5 suffix4356 = some suffix4356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4356
  | decide +kernel

theorem ok_root_4_3_6 : run_root_4_3 T5_6 suffix4356 = some suffix4356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4356
  | decide +kernel

theorem ok_root_4_3_7 : run_root_4_3 T5_7 suffix4356 = some suffix4356 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4356
  | decide +kernel

theorem ok_root_4_3_8 : run_root_4_3 T5_8 suffix4356 = some suffix4357 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_8 ([76569524920300906] ++ tail) = some tail from by
      intro tail
      rfl) suffix4357
  | decide +kernel

theorem ok_root_4_3_9 : run_root_4_3 T5_9 suffix4357 = some suffix4403 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_9 ([0, 0, 21, 21, 4756757363223894, 6071918439496162, 0, 5178402599411062, 472884673294044542, 4853041982295414, 5684821585394298, 6097868699261474, 1049345287923567902, 5029400952994730, 6468385654806642, 0, 328770215554985166, 887216345800911998, 85575354758565166, 5179875630328218, 5834518727522642, 1603288901116177322, 1013317143990750210, 977289588041066666, 5702886699526514, 6556841436878050, 0, 1324065329091079222, 698064732064074950, 220684163281369674, 5372672409360842, 17, 1170942563895979126, 1058353311371963002, 4598521893911226, 1855490308332874634, 1387115749711137746, 1558253493001742602, 499907297538869498, 17, 17, 1963577111358900586, 1197964900176783698, 680873003986187514, 717518900446622494, 177640481302245998] ++ tail) = some tail from by
      intro tail
      rfl) suffix4403
  | decide +kernel

theorem ok_root_4_3_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.l T4_3.l T5_10.l suffix4404 = some suffix4505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.l T4_3.l T5_10.l ([0, 21, 5772035664817358, 5947579576569190, 21, 6950582471596770, 5354779851648230, 5433652698107310, 21, 21, 0, 21, 1303, 1303, 1303, 1303, 1303, 1303, 21, 4853239558852102, 0, 202904872220864510, 293029529657225214, 21, 21, 21, 5656754842115670, 21, 21, 373962458863947774, 446081505293938686, 58947738941739006, 140082772129558526, 5476469353643654, 67, 5806253963222478, 5832461895630358, 67, 67, 1303, 473041727975362542, 67, 67, 1303, 67, 67, 67, 544985054408355806, 67, 67, 67, 67, 67, 5477444126330094, 5617786528066966, 0, 1159, 1159, 21, 21, 1303, 1303, 1303, 1303, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 0, 1303, 21, 21, 21, 6615751485578154, 67, 21, 21, 21, 7803261767571754, 21, 67, 67, 1303, 67, 1303, 67, 1303, 1303, 67, 67, 67, 67, 67, 67, 1303, 67, 21, 6721927313013402] ++ tail) = some tail from by
      intro tail
      rfl) suffix4505
  | decide +kernel

theorem ok_root_4_3_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.l T4_3.l T5_10.r suffix4505 = some suffix4607 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.l T4_3.l T5_10.r ([0, 21, 21, 6166996579270182, 7249237200124802, 5573986551721646, 14804932236660734, 6017862630911350, 6219618811940438, 0, 21, 21, 21, 21, 21, 21, 21, 6316774839696566, 6351748800322862, 21, 21, 21, 7847336822315378, 21, 21, 71588559656861694, 21, 7284263035665282, 0, 374146987838861302, 5665362015305390, 5682765289922310, 21, 1, 67, 1, 5858661246500438, 67, 986329047567044550, 545151995492192238, 617271067691978718, 67, 67, 67, 5308931621560262, 67, 67, 67, 725331018930188246, 67, 67, 67, 67, 474118965281837054, 5797561032953454, 6069501274615694, 0, 6765070335327234, 6826462606269518, 21, 21, 21, 21, 21, 67, 6835078285614238, 6808818922667014, 6870211193625670, 7913028188084602, 26041595459533250, 21, 7793997732854274, 67, 67, 67, 67, 67, 67, 67, 7697455533324754, 67, 67, 67, 67, 67, 67, 67, 67, 0, 6404095887007238, 6579940379532574, 8167994534222306, 7811607132215842, 7947740365347434, 67, 67, 67, 152687390194924082, 67, 80128324944263794, 7011717279382346, 7415697516108830] ++ tail) = some tail from by
      intro tail
      rfl) suffix4607
  | decide +kernel

theorem ok_root_4_3_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.l T4_3.r T5_10.l suffix4607 = some suffix4608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.l T4_3.r T5_10.l ([6555360016575234] ++ tail) = some tail from by
      intro tail
      rfl) suffix4608
  | decide +kernel

theorem ok_root_4_3_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.l T4_3.r T5_10.r suffix4608 = some suffix4609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.l T4_3.r T5_10.r ([7117433821940666] ++ tail) = some tail from by
      intro tail
      rfl) suffix4609
  | decide +kernel

theorem ok_root_4_3_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.r T4_3.l T5_10.l suffix4609 = some suffix4614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.r T4_3.l T5_10.l ([0, 21, 7567278924633794, 8002401742690090, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4614
  | decide +kernel

theorem ok_root_4_3_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.r T4_3.l T5_10.r suffix4614 = some suffix4624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.r T4_3.l T5_10.r ([0, 8099012979898378, 8705556490655914, 21, 21, 8626503008540618, 486385857112471674, 8080776666658890, 8607979330590962, 882703465790813450] ++ tail) = some tail from by
      intro tail
      rfl) suffix4624
  | decide +kernel

theorem ok_root_4_3_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.r T4_3.r T5_10.l suffix4624 = some suffix4624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.r T4_3.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4624
  | decide +kernel

theorem ok_root_4_3_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.r T4_3.r T5_10.r suffix4624 = some suffix4625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.r T4_3.r T5_10.r ([7619386054338978] ++ tail) = some tail from by
      intro tail
      rfl) suffix4625
  | decide +kernel

theorem ok_root_4_3_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.l T4_3.l T5_10.l suffix4625 = some suffix4769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.l T4_3.l T5_10.l ([0, 5371521492188678, 5626088482102982, 6634026143537906, 6976618328832914, 373805155183455878, 0, 545011249414025214, 599142277015285758, 239012524839563262, 302141955602542590, 5265191448305454, 67, 5647769779101262, 5691552709303958, 707070441468571638, 1, 410070120064200702, 1159, 95222474118275070, 5458482106318574, 5528636127338286, 67, 67, 707070647618465734, 67, 67, 67, 67, 67, 1159, 67, 896221836195843974, 869200071011807190, 67, 67, 1159, 67, 5010993716399630, 5212767027011294, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 0, 1159, 67, 6641907903617994, 6720883762297870, 1159, 106935131201075506, 21, 7697455416072594, 1159, 6562425171893470, 1159, 6659139320945774, 1159, 278080661468739898, 1159, 151830166857841050, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 67, 6352620288866954, 6668807073938218, 986294558208486926, 905229189490970526, 202667708103425814, 229978902619242494, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 0, 1159, 6439056556580230, 1159, 6579768358976750, 1159, 1159, 1159, 67, 1159, 67, 1159, 67, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 6079632109214546, 6553929424796702] ++ tail) = some tail from by
      intro tail
      rfl) suffix4769
  | decide +kernel

theorem ok_root_4_3_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.l T4_3.l T5_10.r suffix4769 = some suffix4840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.l T4_3.l T5_10.r ([0, 7442196843961446, 0, 67, 5744131740925654, 1, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 987511369562107902, 5484681465364478, 618594045696937742, 0, 67, 67, 67, 6870022206774422, 67, 224243907838343602, 52821257967630794, 67, 6755673005939894, 341249640223471994, 214968376500419018, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 395265639951433294, 7099141179710470, 277815808686177438, 1148959525243203582, 563851578146283518, 0, 67, 67, 67, 67, 67, 67, 67, 67, 365996642081111990, 258297279121464934, 1159, 1159, 1435522386550578494, 295390488343608510, 1079430153676274690] ++ tail) = some tail from by
      intro tail
      rfl) suffix4840
  | decide +kernel

theorem ok_root_4_3_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.l T4_3.r T5_10.l suffix4840 = some suffix4843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.l T4_3.r T5_10.l ([0, 6835735423834826, 6791269585869674] ++ tail) = some tail from by
      intro tail
      rfl) suffix4843
  | decide +kernel

theorem ok_root_4_3_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.l T4_3.r T5_10.r suffix4843 = some suffix4844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.l T4_3.r T5_10.r ([457555173988162822] ++ tail) = some tail from by
      intro tail
      rfl) suffix4844
  | decide +kernel

theorem ok_root_4_3_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.r T4_3.l T5_10.l suffix4844 = some suffix4853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.r T4_3.l T5_10.l ([0, 79871085645919802, 287603603722467002, 7575559714166538, 8019349801490290, 773363666190857826, 1053197750100817610, 376932129616951010, 611545490919520082] ++ tail) = some tail from by
      intro tail
      rfl) suffix4853
  | decide +kernel

theorem ok_root_4_3_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.r T4_3.l T5_10.r suffix4853 = some suffix4863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.l.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.r T4_3.l T5_10.r ([0, 594472385072019322, 1292530009503086650, 188620216027052050, 459319398633568458, 1517693291812287762, 1526400762479556490, 1976848428448389154, 873219959377885170, 1184442772573091994] ++ tail) = some tail from by
      intro tail
      rfl) suffix4863
  | decide +kernel

theorem ok_root_4_3_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.r T4_3.r T5_10.l suffix4863 = some suffix4864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.r T4_3.r T5_10.l ([7302966939072698] ++ tail) = some tail from by
      intro tail
      rfl) suffix4864
  | decide +kernel

theorem ok_root_4_3_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.r T4_3.r T5_10.r suffix4864 = some suffix4865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_3.r.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.r T4_3.r T5_10.r ([8493518401862090] ++ tail) = some tail from by
      intro tail
      rfl) suffix4865
  | decide +kernel

theorem ok_root_4_3_10_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.l.l suffix4866 = some suffix4867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.l.l ([391820481572834702] ++ tail) = some tail from by
      intro tail
      rfl) suffix4867
  | decide +kernel

theorem ok_root_4_3_10_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.l.r suffix4867 = some suffix4900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.l.r ([0, 1303, 1303, 1303, 439, 1303, 1303, 1303, 439, 1303, 1303, 1303, 439, 1303, 67, 1303, 439, 1303, 1303, 1303, 439, 1303, 439, 439, 439, 1303, 1303, 1303, 439, 1303, 67, 1303, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix4900
  | decide +kernel

theorem ok_root_4_3_10_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.l.l suffix4900 = some suffix4901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.l.l ([5047011319975174] ++ tail) = some tail from by
      intro tail
      rfl) suffix4901
  | decide +kernel

theorem ok_root_4_3_10_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.l.r suffix4901 = some suffix4902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.l.r ([5073090478747118] ++ tail) = some tail from by
      intro tail
      rfl) suffix4902
  | decide +kernel

theorem ok_root_4_3_10_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.l.l suffix4902 = some suffix4903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.l.l ([5843847387507122] ++ tail) = some tail from by
      intro tail
      rfl) suffix4903
  | decide +kernel

theorem ok_root_4_3_10_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.l.r suffix4903 = some suffix4933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.l.r ([0, 1303, 1303, 439, 1303, 1303, 1303, 67, 1303, 439, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 439, 1303, 1303, 1303, 439, 1303, 67, 1303, 439, 1303, 1303, 1303, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix4933
  | decide +kernel

theorem ok_root_4_3_10_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.l.l suffix4933 = some suffix4934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4934
  | decide +kernel

theorem ok_root_4_3_10_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.l.r suffix4934 = some suffix4945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.l.r ([0, 439, 439, 439, 439, 439, 439, 439, 1303, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix4945
  | decide +kernel

theorem ok_root_4_3_10_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.l.l suffix4945 = some suffix4978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.l.l ([0, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1159, 1159, 1303, 1303, 1159, 67, 1159, 1159, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1159, 1303, 1303, 1303, 1159, 67, 1159, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix4978
  | decide +kernel

theorem ok_root_4_3_10_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.l.r suffix4978 = some suffix5011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.l.r ([0, 67, 67, 1303, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1303, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5011
  | decide +kernel

theorem ok_root_4_3_10_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.l.l suffix5011 = some suffix5012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.l.l ([31531901649473030] ++ tail) = some tail from by
      intro tail
      rfl) suffix5012
  | decide +kernel

theorem ok_root_4_3_10_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.l.r suffix5012 = some suffix5045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.l.r ([0, 1303, 572006686532227070, 21, 238995130213462014, 1303, 439, 1303, 439, 680049200152858550, 698072265956675558, 310938478129655782, 374050316714979310, 1303, 67, 5362111722143366, 5379514979991254, 1303, 439, 616998925595176894, 439, 1303, 67, 1303, 439, 1303, 67, 779128512146911102, 763, 67, 67, 1303, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix5045
  | decide +kernel

theorem ok_root_4_3_10_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.l.l suffix5045 = some suffix5076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.l.l ([0, 1159, 1303, 1303, 1303, 1303, 1303, 1303, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix5076
  | decide +kernel

theorem ok_root_4_3_10_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.l.r suffix5076 = some suffix5109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.l.r ([0, 67, 67, 67, 67, 67, 67, 1303, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5109
  | decide +kernel

theorem ok_root_4_3_10_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.l.l suffix5109 = some suffix5125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.l.l ([0, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1159, 1303] ++ tail) = some tail from by
      intro tail
      rfl) suffix5125
  | decide +kernel

theorem ok_root_4_3_10_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.l.r suffix5125 = some suffix5155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.l.r ([0, 1303, 67, 439, 1303, 1303, 67, 67, 1303, 1303, 1303, 67, 1303, 1303, 1303, 67, 1303, 439, 1303, 67, 1303, 439, 67, 67, 1303, 67, 67, 67, 1303, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5155
  | decide +kernel

theorem ok_root_4_3_10_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.l T5_10.l.l suffix5155 = some suffix5156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.l T5_10.l.l ([1423145113765637198] ++ tail) = some tail from by
      intro tail
      rfl) suffix5156
  | decide +kernel

theorem ok_root_4_3_10_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.l T5_10.l.r suffix5156 = some suffix5185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.l T5_10.l.r ([0, 1303, 1303, 1303, 439, 1303, 1303, 1303, 439, 1303, 1303, 1303, 439, 1303, 1303, 1303, 439, 2666138275693559062, 2287835649380662670, 1303, 439, 1303, 1303, 175, 175, 1303, 1303, 175, 175] ++ tail) = some tail from by
      intro tail
      rfl) suffix5185
  | decide +kernel

theorem ok_root_4_3_10_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.r T5_10.l.l suffix5185 = some suffix5186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.r T5_10.l.l ([626007670752472278] ++ tail) = some tail from by
      intro tail
      rfl) suffix5186
  | decide +kernel

theorem ok_root_4_3_10_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.r T5_10.l.r suffix5186 = some suffix5203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_3.l.r T5_10.l.r ([0, 439, 439, 1303, 439, 439, 175, 439, 439, 439, 439, 175, 175, 175, 175, 175, 175] ++ tail) = some tail from by
      intro tail
      rfl) suffix5203
  | decide +kernel

theorem ok_root_4_3_10_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.l T5_10.l.l suffix5203 = some suffix5204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.l T5_10.l.l ([743595315102664882] ++ tail) = some tail from by
      intro tail
      rfl) suffix5204
  | decide +kernel

theorem ok_root_4_3_10_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.l T5_10.l.r suffix5204 = some suffix5230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.l T5_10.l.r ([0, 1303, 1303, 1303, 439, 1303, 439, 1303, 1303, 1303, 439, 1303, 1303, 1303, 439, 1303, 439, 1303, 1303, 1303, 175, 175, 1303, 1303, 1303, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix5230
  | decide +kernel

theorem ok_root_4_3_10_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.r T5_10.l.l suffix5230 = some suffix5231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.r T5_10.l.l ([5628510926792834] ++ tail) = some tail from by
      intro tail
      rfl) suffix5231
  | decide +kernel

theorem ok_root_4_3_10_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.r T5_10.l.r suffix5231 = some suffix5249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_3.l.r T5_10.l.r ([0, 439, 439, 439, 439, 439, 439, 1303, 439, 439, 439, 175, 175, 175, 175, 175, 175, 175] ++ tail) = some tail from by
      intro tail
      rfl) suffix5249
  | decide +kernel

theorem ok_root_4_3_10_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.l T5_10.l.l suffix5249 = some suffix5278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.l T5_10.l.l ([0, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1159, 1159, 1303, 1303, 1303, 175, 1303, 175, 17, 1303, 2143720349610863902, 175, 1303, 1303, 1303, 175] ++ tail) = some tail from by
      intro tail
      rfl) suffix5278
  | decide +kernel

theorem ok_root_4_3_10_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.l T5_10.l.r suffix5278 = some suffix5311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.l T5_10.l.r ([0, 1303, 67, 1303, 1303, 67, 67, 175, 67, 67, 67, 1303, 67, 67, 67, 67, 67, 1303, 1303, 175, 175, 175, 67, 175, 175, 1303, 67, 175, 175, 67, 67, 175, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5311
  | decide +kernel

theorem ok_root_4_3_10_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.r T5_10.l.l suffix5311 = some suffix5312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.r T5_10.l.l ([1067360227917008014] ++ tail) = some tail from by
      intro tail
      rfl) suffix5312
  | decide +kernel

theorem ok_root_4_3_10_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.r T5_10.l.r suffix5312 = some suffix5345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_3.l.r T5_10.l.r ([0, 175, 439, 1148424076501454558, 439, 175, 175, 175, 175, 1303, 763, 1252006859324239534, 763, 175, 67, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 175, 67, 175, 175] ++ tail) = some tail from by
      intro tail
      rfl) suffix5345
  | decide +kernel

theorem ok_root_4_3_10_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.l T5_10.l.l suffix5345 = some suffix5366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.l T5_10.l.l ([0, 1303, 1303, 1303, 1303, 1303, 1303, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1303, 175, 1303, 1303, 1303, 175, 1303] ++ tail) = some tail from by
      intro tail
      rfl) suffix5366
  | decide +kernel

theorem ok_root_4_3_10_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.l T5_10.l.r suffix5366 = some suffix5399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.l T5_10.l.r ([0, 67, 67, 67, 67, 67, 67, 1303, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1303, 67, 175, 67, 1303, 67, 175, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5399
  | decide +kernel

theorem ok_root_4_3_10_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.r T5_10.l.l suffix5399 = some suffix5418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.r T5_10.l.l ([0, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 175, 175, 175, 1303, 175, 175, 175, 175] ++ tail) = some tail from by
      intro tail
      rfl) suffix5418
  | decide +kernel

theorem ok_root_4_3_10_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.r T5_10.l.r suffix5418 = some suffix5451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_3.l.r T5_10.l.r ([0, 175, 67, 175, 175, 1303, 67, 1303, 439, 67, 67, 175, 67, 67, 67, 1303, 67, 175, 175, 175, 175, 175, 175, 175, 175, 175, 67, 175, 175, 175, 67, 175, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5451
  | decide +kernel

theorem ok_root_4_3_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_3.l.v).add T5_10.l.v) T1_4.r T2_1.l T3_4.l T4_3.l T5_10.l suffix4865 = some suffix5451 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.l T3_4.l T4_3.l T5_10.l suffix4866 = some suffix5451
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5155)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4945)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4867)
            · exact ok_root_4_3_10_b16_b0
            · exact ok_root_4_3_10_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4901)
            · exact ok_root_4_3_10_b16_b2
            · exact ok_root_4_3_10_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4903)
            · exact ok_root_4_3_10_b16_b4
            · exact ok_root_4_3_10_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4934)
            · exact ok_root_4_3_10_b16_b6
            · exact ok_root_4_3_10_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5045)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4978)
            · exact ok_root_4_3_10_b16_b8
            · exact ok_root_4_3_10_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5012)
            · exact ok_root_4_3_10_b16_b10
            · exact ok_root_4_3_10_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
            · exact ok_root_4_3_10_b16_b12
            · exact ok_root_4_3_10_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5125)
            · exact ok_root_4_3_10_b16_b14
            · exact ok_root_4_3_10_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5249)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5203)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5156)
            · exact ok_root_4_3_10_b16_b16
            · exact ok_root_4_3_10_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5186)
            · exact ok_root_4_3_10_b16_b18
            · exact ok_root_4_3_10_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5204)
            · exact ok_root_4_3_10_b16_b20
            · exact ok_root_4_3_10_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5231)
            · exact ok_root_4_3_10_b16_b22
            · exact ok_root_4_3_10_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5345)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5278)
            · exact ok_root_4_3_10_b16_b24
            · exact ok_root_4_3_10_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5312)
            · exact ok_root_4_3_10_b16_b26
            · exact ok_root_4_3_10_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5366)
            · exact ok_root_4_3_10_b16_b28
            · exact ok_root_4_3_10_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5418)
            · exact ok_root_4_3_10_b16_b30
            · exact ok_root_4_3_10_b16_b31

theorem ok_root_4_3_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.l suffix5452 = some suffix5485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.l ([0, 1450165354664406750, 1531230087861022446, 439, 439, 439, 1040337608436756446, 439, 439, 1504208498653277886, 1558251625495760598, 439, 439, 67, 1487, 439, 439, 439, 2080669680243150358, 439, 439, 439, 439, 439, 439, 2008612060418780654, 2071662412277403134, 439, 439, 67, 439, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix5485
  | decide +kernel

theorem ok_root_4_3_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.r suffix5485 = some suffix5502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.l T5_10.r.r ([0, 1487, 439, 1612294752346623726, 1112394764405149638, 1487, 1487, 439, 743530221233508350, 1487, 439, 2134712772734340622, 439, 1487, 1487, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix5502
  | decide +kernel

theorem ok_root_4_3_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.l suffix5502 = some suffix5523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.l ([0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix5523
  | decide +kernel

theorem ok_root_4_3_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.r suffix5523 = some suffix5524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_3.l.r T5_10.r.r ([257651849545478142] ++ tail) = some tail from by
      intro tail
      rfl) suffix5524
  | decide +kernel

theorem ok_root_4_3_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.l suffix5524 = some suffix5557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.l ([0, 1303, 1487, 439, 439, 1303, 8491221329415014, 439, 439, 67, 1487, 439, 439, 1303, 1487, 439, 439, 439, 439, 439, 439, 1303, 1487, 439, 439, 67, 67, 67, 439, 67, 1303, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix5557
  | decide +kernel

theorem ok_root_4_3_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.r suffix5557 = some suffix5586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.l T5_10.r.r ([0, 1487, 439, 1487, 21, 1487, 1487, 439, 6025769867218734, 1487, 1487, 439, 8000757500033642, 1487, 1487, 439, 439, 1487, 1487, 439, 8714095723424394, 1487, 1487, 439, 439, 1487, 1487, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix5586
  | decide +kernel

theorem ok_root_4_3_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.l suffix5586 = some suffix5612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.l ([0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix5612
  | decide +kernel

theorem ok_root_4_3_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.r suffix5612 = some suffix5635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_3.l.r T5_10.r.r ([0, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix5635
  | decide +kernel

theorem ok_root_4_3_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.r.l suffix5635 = some suffix5668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.r.l ([0, 67, 67, 67, 1130409214403956622, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5668
  | decide +kernel

theorem ok_root_4_3_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.r.r suffix5668 = some suffix5696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.l T5_10.r.r ([0, 1639316281391427286, 1161934300176715702, 67, 1351191097738162174, 698406272628011006, 788557309745098750, 67, 1224984634830385054, 67, 67, 869630787444920318, 2125705504768593414, 2179748648799317526, 1720381186269302454, 1765417113865432774, 67, 1487, 67, 1531229710071640006, 67, 1, 67, 1783431435073949374, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5696
  | decide +kernel

theorem ok_root_4_3_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.r.l suffix5696 = some suffix5729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.r.l ([0, 439, 439, 439, 439, 67, 439, 439, 439, 67, 815297578620309470, 428154964635504622, 491275599313866734, 67, 67, 439, 439, 439, 439, 439, 439, 67, 67, 439, 439, 67, 67, 439, 439, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5729
  | decide +kernel

theorem ok_root_4_3_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.r.r suffix5729 = some suffix5753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_3.l.r T5_10.r.r ([0, 779339090215981030, 439, 320481577575231486, 439, 860395035876028366, 67, 410553475624988670, 439, 439, 1306049513980333982, 439, 439, 439, 439, 439, 763, 1342078242288250774, 439, 959465388635434974, 67, 439, 439, 439] ++ tail) = some tail from by
      intro tail
      rfl) suffix5753
  | decide +kernel

theorem ok_root_4_3_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.r.l suffix5753 = some suffix5786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.r.l ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5786
  | decide +kernel

theorem ok_root_4_3_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.r.r suffix5786 = some suffix5819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.l T5_10.r.r ([0, 67, 1487, 67, 958164182947221502, 67, 1487, 67, 1487, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1487, 67, 439, 67, 1487, 67, 439, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5819
  | decide +kernel

theorem ok_root_4_3_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.r.l suffix5819 = some suffix5852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.r.l ([0, 67, 67, 439, 439, 67, 67, 439, 439, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 439, 439, 67, 67, 439, 439, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5852
  | decide +kernel

theorem ok_root_4_3_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.r.r suffix5852 = some suffix5885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_3.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_3.l.r T5_10.r.r ([0, 439, 439, 439, 439, 439, 439, 439, 439, 67, 60429166863425062, 439, 439, 67, 67, 67, 439, 67, 439, 439, 439, 67, 439, 439, 439, 67, 67, 67, 439, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix5885
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_01
