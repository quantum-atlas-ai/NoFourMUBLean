import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_01.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_2_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.l T4_2.r T5_10.r suffix2466 = some suffix2619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.l T4_2.r T5_10.r ([0, 5816265153220510, 6097310667296254, 7549386014419938, 7241059472919370, 1, 5841751548669838, 8010801871994206, 7434195159997462, 0, 851301082441682942, 986382511118069758, 2323864283475942790, 2287835830062357966, 2305849781870599542, 2981390464499899590, 1204667628569534462, 2368900365665451558, 1667412092627550206, 0, 1013315881823727518, 167113968994029566, 21, 1, 626164205500059630, 320201051651559422, 5370959337746254, 5361965768495046, 1828467981002460742, 1288035639339183902, 1360093164691132214, 1441158524843503366, 1487, 572086315200237566, 743302162764648446, 1855489501440577070, 1, 1360093181820767998, 1414136291491770142, 1513215981392277230, 1585273455229734734, 689135813360881662, 824340447502462974, 753215702593482750, 52499478351330934, 1264903633749679574, 0, 21, 21, 340697487425044478, 768591850638745598, 21, 6791570241404006, 8441579118983226, 21, 21, 5188092454793174, 419800449513730046, 7778716240297346, 8086252885286810, 18013265492387378, 522416088716551938, 21, 21, 318127301207126014, 827117055048024062, 7571977549311794, 422039031607496702, 7924812493098614, 278342593338454014, 7963755511446782, 8310865930587938, 7777870027722182, 0, 1, 1, 2954368694878502102, 1564700327130804222, 1, 1893229827160670206, 0, 1, 500300944553439230, 5212440793903078, 1, 67, 67, 67, 1, 67, 1657330911778508614, 67, 67, 67, 67, 67, 67, 67, 67, 0, 0, 1083285761812885502, 1425286482643165182, 1533329876659941374, 1222761539045523454, 1511154131921870846, 718869322244640746, 1151315290174308350, 1623278199953080318, 1830645646409170942, 1312917385805061970, 1547284371031330814, 2273674013409459422, 0, 763692628441792510, 1097064223321190398, 6712422559013974, 6800177322433726, 8687706183751722, 8098068012325114, 8265000413985098, 1141700168918220798, 1, 67, 6817546103217446, 251978739729037338, 80287474386991354, 143496022650255682, 67, 1218600188509384702, 67, 67, 196754917385629694, 786782891787120638, 67, 341216439217623038, 67, 67, 67, 67, 67, 1232243202889158654, 67, 67, 0, 1479901008083722238, 1209865062799691774, 1169605984299155454, 836589978608017406, 1, 67, 1516053134451355646, 1223529960138477566] ++ tail) = some tail from by
      intro tail
      rfl) suffix2619
  | decide +kernel

theorem ok_root_4_2_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.r T4_2.l T5_10.l suffix2619 = some suffix2620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.r T4_2.l T5_10.l ([1300013650486094426] ++ tail) = some tail from by
      intro tail
      rfl) suffix2620
  | decide +kernel

theorem ok_root_4_2_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.r T4_2.l T5_10.r suffix2620 = some suffix2621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.r T4_2.l T5_10.r ([2273296236676721130] ++ tail) = some tail from by
      intro tail
      rfl) suffix2621
  | decide +kernel

theorem ok_root_4_2_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.r T4_2.r T5_10.l suffix2621 = some suffix2630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_1.l T3_4.r T4_2.r T5_10.l ([0, 8248588760684602, 459340640575538450, 21, 8126311380842170, 1080045431543624850, 1688224302579140058, 7968217548584322, 8830057782613458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2630
  | decide +kernel

theorem ok_root_4_2_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.r T4_2.r T5_10.r suffix2630 = some suffix2637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_1.l T3_4.r T4_2.r T5_10.r ([0, 1310546628316227202, 8891390527170378, 810646035178661906, 2111694183745193666, 855682133953459970, 1526718074737813458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2637
  | decide +kernel

theorem ok_root_4_2_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.l T4_2.l T5_10.l suffix2637 = some suffix2638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.l T4_2.l T5_10.l ([1963577757252595710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2638
  | decide +kernel

theorem ok_root_4_2_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.l T4_2.l T5_10.r suffix2638 = some suffix2639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.l T4_2.l T5_10.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2639
  | decide +kernel

theorem ok_root_4_2_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.l T4_2.r T5_10.l suffix2639 = some suffix2820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.l T4_2.r T5_10.l ([0, 743100581566721814, 869587952339677182, 4694488634204030, 176270572159827966, 6379831293795446, 115415649693466070, 6511181027711858, 7029651930840142, 653027936381820782, 258439823151332478, 529367708286844158, 1900527345528520642, 0, 1, 1590899554107240446, 1, 2305849678640753926, 1, 2828267741927799870, 1865223895512924158, 2068338289250377726, 2323864008405675254, 1159, 2419398960111124478, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 0, 1450165079728172694, 995301182549577566, 1, 716078065639747550, 779277804992180222, 1159, 67, 1, 1157430760469466918, 1, 1159, 1, 1159, 500282892730929150, 67, 67, 67, 67, 67, 67, 67, 67, 1159, 1, 1159, 67, 1159, 67, 67, 67, 986508217396636862, 1811862456681877130, 0, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 0, 1159, 1204236211005648894, 1159, 67, 582828393514368554, 862323729603686210, 1159, 251310031192979626, 1159, 1591268508596637694, 1159, 6421747678879118, 1159, 1159, 467491549119248562, 67, 67, 67, 67, 1159, 67, 67, 67, 1159, 67, 67, 67, 1159, 1159, 1159, 67, 2098684361286134966, 2269820940850204118, 2098684436717764250, 0, 1159, 17, 1159, 1, 1159, 1963575617334808102, 1159, 1159, 1159, 1945563118401936670, 2559648372091431998, 418921130212982246, 0, 1159, 6245550949097078, 1159, 1159, 1159, 67, 1159, 1159, 1159, 1159, 1159, 1159, 1159, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix2820
  | decide +kernel

theorem ok_root_4_2_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.l T4_2.r T5_10.r suffix2820 = some suffix2867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.l.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.l T4_2.r T5_10.r ([0, 7794185608265118, 0, 1, 0, 67, 67, 67, 67, 67, 67, 67, 67, 1, 0, 1992300475593736190, 9, 0, 1483705304974847998, 67, 1, 558249833723328530, 314518579456243954, 6606173499137526, 530708893450369266, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1553157794552286918, 0, 67, 0, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix2867
  | decide +kernel

theorem ok_root_4_2_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.r T4_2.l T5_10.l suffix2867 = some suffix2868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.r T4_2.l T5_10.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2868
  | decide +kernel

theorem ok_root_4_2_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.r T4_2.l T5_10.r suffix2868 = some suffix2868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_2.l.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.r T4_2.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2868
  | decide +kernel

theorem ok_root_4_2_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.r T4_2.r T5_10.l suffix2868 = some suffix2875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.l.v) T1_4.l T2_1.r T3_4.r T4_2.r T5_10.l ([0, 1939884870451807642, 9, 575623998201656602, 1318946068191647298, 1543523654627382794, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2875
  | decide +kernel

theorem ok_root_4_2_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.r T4_2.r T5_10.r suffix2875 = some suffix2887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_4.r.v).add T4_2.r.v).add T5_10.r.v) T1_4.l T2_1.r T3_4.r T4_2.r T5_10.r ([0, 9, 0, 9, 9, 67, 67, 9, 67, 67, 2201888402472347578, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2887
  | decide +kernel

theorem ok_root_4_2_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_1.l T3_4.l T4_2.l T5_10.l suffix2887 = some suffix2894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.l.v) T1_4.r T2_1.l T3_4.l T4_2.l T5_10.l ([0, 2801282535311547282, 2928033900464708394, 3163439802796218410, 2891318965316393842, 3215674998521863174, 3681142859332851802] ++ tail) = some tail from by
      intro tail
      rfl) suffix2894
  | decide +kernel

theorem ok_root_4_2_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_1.l T3_4.l T4_2.l T5_10.r suffix2894 = some suffix2895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_2.l.v).add T5_10.r.v) T1_4.r T2_1.l T3_4.l T4_2.l T5_10.r ([2964912123827723794] ++ tail) = some tail from by
      intro tail
      rfl) suffix2895
  | decide +kernel

theorem ok_root_4_2_10_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.l suffix2896 = some suffix2897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.l ([2035635053719641142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2897
  | decide +kernel

theorem ok_root_4_2_10_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.r suffix2897 = some suffix2898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.r ([2296843926654524694] ++ tail) = some tail from by
      intro tail
      rfl) suffix2898
  | decide +kernel

theorem ok_root_4_2_10_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.l suffix2898 = some suffix2899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.l ([1261015561548401870] ++ tail) = some tail from by
      intro tail
      rfl) suffix2899
  | decide +kernel

theorem ok_root_4_2_10_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.r suffix2899 = some suffix2932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.r ([0, 1303, 2350886001381842254, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 2341878716227861822, 1303, 67, 1303, 67, 67, 67, 1303, 2783231874695666878, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 2738195783932820654, 1303, 1303, 1303, 1303, 1303, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix2932
  | decide +kernel

theorem ok_root_4_2_10_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.l suffix2932 = some suffix2933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.l ([1973676146722306242] ++ tail) = some tail from by
      intro tail
      rfl) suffix2933
  | decide +kernel

theorem ok_root_4_2_10_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.r suffix2933 = some suffix2946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.r ([0, 1303, 3234657044321540394, 13, 3608592101052258410, 1303, 1119087329932934218, 13, 1132949972351728226, 3563573636918941810, 1303, 3617489289132120234, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2946
  | decide +kernel

theorem ok_root_4_2_10_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.l suffix2946 = some suffix2947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.l ([401568033683302866] ++ tail) = some tail from by
      intro tail
      rfl) suffix2947
  | decide +kernel

theorem ok_root_4_2_10_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.r suffix2947 = some suffix2979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.r ([0, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 67, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 67, 1303, 1303, 1303, 1303] ++ tail) = some tail from by
      intro tail
      rfl) suffix2979
  | decide +kernel

theorem ok_root_4_2_10_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.l suffix2979 = some suffix2980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.l ([2269821916305959930] ++ tail) = some tail from by
      intro tail
      rfl) suffix2980
  | decide +kernel

theorem ok_root_4_2_10_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.r suffix2980 = some suffix2981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.r ([2234458313322921718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2981
  | decide +kernel

theorem ok_root_4_2_10_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.l suffix2981 = some suffix3014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.l ([0, 1303, 1303, 1303, 1303, 1159, 1303, 1159, 67, 1159, 1159, 1159, 67, 1159, 67, 1159, 67, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1159, 2612094891237219446, 1159, 1159, 1159, 1159, 1159, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix3014
  | decide +kernel

theorem ok_root_4_2_10_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.r suffix3014 = some suffix3047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.r ([0, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix3047
  | decide +kernel

theorem ok_root_4_2_10_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.l suffix3047 = some suffix3050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.l ([0, 1303, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix3050
  | decide +kernel

theorem ok_root_4_2_10_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.r suffix3050 = some suffix3070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.r ([0, 3707403123728324730, 3707552545581832346, 1415849916207733526, 1402479854499020106, 1375695751414778254, 1357866070573275926, 3824329588264147130, 3833521393702541522, 1699238042777648090, 67, 1605111051259132446, 1627774184561495002, 1303, 3680407733946816730, 4104938509616289058, 3743176739728136450, 67, 13, 4267085739751118074] ++ tail) = some tail from by
      intro tail
      rfl) suffix3070
  | decide +kernel

theorem ok_root_4_2_10_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.l suffix3070 = some suffix3093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.l ([0, 1159, 1303, 1159, 1159, 1303, 1159, 1303, 1159, 1159, 1159, 67, 1159, 1159, 1159, 1303, 1159, 1303, 1303, 1159, 1159, 67, 1159] ++ tail) = some tail from by
      intro tail
      rfl) suffix3093
  | decide +kernel

theorem ok_root_4_2_10_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.r suffix3093 = some suffix3126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.r ([0, 67, 67, 67, 67, 1303, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 1303, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix3126
  | decide +kernel

theorem ok_root_4_2_10_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.l suffix3126 = some suffix3127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.l ([2801247247977732986] ++ tail) = some tail from by
      intro tail
      rfl) suffix3127
  | decide +kernel

theorem ok_root_4_2_10_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.r suffix3127 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.l.r ([2954932318709488402] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_4_2_10_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.l suffix3128 = some suffix3129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.l ([2116699752556649450] ++ tail) = some tail from by
      intro tail
      rfl) suffix3129
  | decide +kernel

theorem ok_root_4_2_10_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.r suffix3129 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.l.r ([2377908608311737486] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel

theorem ok_root_4_2_10_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.l suffix3130 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel

theorem ok_root_4_2_10_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.r suffix3130 = some suffix3131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.l.r ([3208176560544684058] ++ tail) = some tail from by
      intro tail
      rfl) suffix3131
  | decide +kernel

theorem ok_root_4_2_10_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.l suffix3131 = some suffix3132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.l ([2162510672117176402] ++ tail) = some tail from by
      intro tail
      rfl) suffix3132
  | decide +kernel

theorem ok_root_4_2_10_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.r suffix3132 = some suffix3148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.r T5_10.l.r ([0, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303, 1303] ++ tail) = some tail from by
      intro tail
      rfl) suffix3148
  | decide +kernel

theorem ok_root_4_2_10_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.l suffix3148 = some suffix3149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.l ([2837275709842914138] ++ tail) = some tail from by
      intro tail
      rfl) suffix3149
  | decide +kernel

theorem ok_root_4_2_10_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.r suffix3149 = some suffix3150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.l T5_10.l.r ([3134566173459356610] ++ tail) = some tail from by
      intro tail
      rfl) suffix3150
  | decide +kernel

theorem ok_root_4_2_10_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.l suffix3150 = some suffix3151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.l ([2278829085604977594] ++ tail) = some tail from by
      intro tail
      rfl) suffix3151
  | decide +kernel

theorem ok_root_4_2_10_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.r suffix3151 = some suffix3152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.l T4_2.r.r T5_10.l.r ([2504009097071410246] ++ tail) = some tail from by
      intro tail
      rfl) suffix3152
  | decide +kernel

theorem ok_root_4_2_10_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.l suffix3152 = some suffix3152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3152
  | decide +kernel

theorem ok_root_4_2_10_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.r suffix3152 = some suffix3153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.l T5_10.l.r ([3509653955682506818] ++ tail) = some tail from by
      intro tail
      rfl) suffix3153
  | decide +kernel

theorem ok_root_4_2_10_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.l suffix3153 = some suffix3154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.l.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.l ([2477331637391235258] ++ tail) = some tail from by
      intro tail
      rfl) suffix3154
  | decide +kernel

theorem ok_root_4_2_10_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.r suffix3154 = some suffix3181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.l.r.v) T1_4.r.r T2_1.l.r T3_4.l.r T4_2.r.r T5_10.l.r ([0, 1303, 67, 67, 67, 1303, 1303, 67, 67, 67, 67, 67, 1303, 67, 67, 67, 1303, 1303, 67, 1303, 1303, 67, 67, 67, 1303, 1303, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix3181
  | decide +kernel

theorem ok_root_4_2_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_4.l.v).add T4_2.r.v).add T5_10.l.v) T1_4.r T2_1.l T3_4.l T4_2.r T5_10.l suffix2895 = some suffix3181 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.l T3_4.l T4_2.r T5_10.l suffix2896 = some suffix3181
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2979)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2897)
            · exact ok_root_4_2_10_b18_b0
            · exact ok_root_4_2_10_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2899)
            · exact ok_root_4_2_10_b18_b2
            · exact ok_root_4_2_10_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
            · exact ok_root_4_2_10_b18_b4
            · exact ok_root_4_2_10_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2947)
            · exact ok_root_4_2_10_b18_b6
            · exact ok_root_4_2_10_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2980)
            · exact ok_root_4_2_10_b18_b8
            · exact ok_root_4_2_10_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3014)
            · exact ok_root_4_2_10_b18_b10
            · exact ok_root_4_2_10_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3070)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3050)
            · exact ok_root_4_2_10_b18_b12
            · exact ok_root_4_2_10_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3093)
            · exact ok_root_4_2_10_b18_b14
            · exact ok_root_4_2_10_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
            · exact ok_root_4_2_10_b18_b16
            · exact ok_root_4_2_10_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
            · exact ok_root_4_2_10_b18_b18
            · exact ok_root_4_2_10_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
            · exact ok_root_4_2_10_b18_b20
            · exact ok_root_4_2_10_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3132)
            · exact ok_root_4_2_10_b18_b22
            · exact ok_root_4_2_10_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
            · exact ok_root_4_2_10_b18_b24
            · exact ok_root_4_2_10_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
            · exact ok_root_4_2_10_b18_b26
            · exact ok_root_4_2_10_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3152)
            · exact ok_root_4_2_10_b18_b28
            · exact ok_root_4_2_10_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3154)
            · exact ok_root_4_2_10_b18_b30
            · exact ok_root_4_2_10_b18_b31

theorem ok_root_4_2_10_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.r.l suffix3182 = some suffix3183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.r.l ([2576744058785373326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3183
  | decide +kernel

theorem ok_root_4_2_10_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.r.r suffix3183 = some suffix3184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.l T5_10.r.r ([2802561451619785698] ++ tail) = some tail from by
      intro tail
      rfl) suffix3184
  | decide +kernel

theorem ok_root_4_2_10_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.r.l suffix3184 = some suffix3217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.r.l ([0, 2413936353248836958, 1487, 1945561665711042070, 2017619216824389158, 1487, 1487, 1756410636064050790, 1487, 2386914669585390934, 2431950622942911854, 1963575995492732414, 2017619139523464726, 2476986945575140694, 1487, 67, 1487, 5, 5, 2440958002477170022, 5, 5, 1487, 2585073525560081710, 1487, 2783231754470202558, 5, 2413936318822096214, 2467979488614227294, 3125505738391206998, 1487, 67, 1487] ++ tail) = some tail from by
      intro tail
      rfl) suffix3217
  | decide +kernel

theorem ok_root_4_2_10_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.r.r suffix3217 = some suffix3227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.l T4_2.r.r T5_10.r.r ([0, 1487, 2071662283545792038, 1487, 1487, 1487, 1487, 1487, 1487, 1487] ++ tail) = some tail from by
      intro tail
      rfl) suffix3227
  | decide +kernel

theorem ok_root_4_2_10_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.r.l suffix3227 = some suffix3228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.r.l ([1425798297259474134] ++ tail) = some tail from by
      intro tail
      rfl) suffix3228
  | decide +kernel

theorem ok_root_4_2_10_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.r.r suffix3228 = some suffix3229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.l T5_10.r.r ([3002030774124812650] ++ tail) = some tail from by
      intro tail
      rfl) suffix3229
  | decide +kernel

theorem ok_root_4_2_10_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.r.l suffix3229 = some suffix3262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.r.l ([0, 250767560268586430, 1487, 7739735410101430, 1487, 255671635120872314, 305549566843821446, 206769755654882658, 1487, 304516283649531902, 1487, 67, 1487, 471554145682828438, 1487, 1303, 1487, 3351759233174477162, 1487, 1303, 1487, 3672751206536582562, 1487, 1303, 1487, 3387620878706547130, 1487, 67, 1487, 3789836043579037066, 1487, 1303, 1487] ++ tail) = some tail from by
      intro tail
      rfl) suffix3262
  | decide +kernel

theorem ok_root_4_2_10_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.r.r suffix3262 = some suffix3281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.l T3_4.l.r T4_2.r.r T5_10.r.r ([0, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 1487, 1487] ++ tail) = some tail from by
      intro tail
      rfl) suffix3281
  | decide +kernel

theorem ok_root_4_2_10_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.r.l suffix3281 = some suffix3282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.r.l ([2855448206089657750] ++ tail) = some tail from by
      intro tail
      rfl) suffix3282
  | decide +kernel

theorem ok_root_4_2_10_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.r.r suffix3282 = some suffix3283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.l T5_10.r.r ([3072465056231857334] ++ tail) = some tail from by
      intro tail
      rfl) suffix3283
  | decide +kernel

theorem ok_root_4_2_10_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.r.l suffix3283 = some suffix3316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.r.l ([0, 67, 2413936138534198622, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 2792238850679348422, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix3316
  | decide +kernel

theorem ok_root_4_2_10_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.r.r suffix3316 = some suffix3331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.l T4_2.r.r T5_10.r.r ([0, 1, 1487, 1487, 1, 67, 5, 2495000974742887782, 1487, 67, 1487, 67, 67, 67, 2810253000189631934] ++ tail) = some tail from by
      intro tail
      rfl) suffix3331
  | decide +kernel

theorem ok_root_4_2_10_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.r.l suffix3331 = some suffix3332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.r.l ([2055677721576939258] ++ tail) = some tail from by
      intro tail
      rfl) suffix3332
  | decide +kernel

theorem ok_root_4_2_10_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.r.r suffix3332 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.l T5_10.r.r ([2317272377207529470] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_4_2_10_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.r.l suffix3333 = some suffix3366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.r.l ([0, 67, 67, 67, 67, 67, 908376443737145342, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix3366
  | decide +kernel

theorem ok_root_4_2_10_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.r.r suffix3366 = some suffix3395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.l.r.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.l T2_1.l.r T3_4.l.r T4_2.r.r T5_10.r.r ([0, 1487, 67, 1487, 1487, 1487, 1487, 67, 67, 1903186235767263230, 1745697558104125438, 67, 1673933942040948734, 1487, 1487, 67, 1487, 1487, 1487, 67, 1487, 67, 3662705094085843482, 67, 67, 67, 4277033587758339562, 67, 67] ++ tail) = some tail from by
      intro tail
      rfl) suffix3395
  | decide +kernel

theorem ok_root_4_2_10_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.r.l suffix3395 = some suffix3396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3396
  | decide +kernel

theorem ok_root_4_2_10_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.r.r suffix3396 = some suffix3396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.l T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3396
  | decide +kernel

theorem ok_root_4_2_10_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.r.l suffix3396 = some suffix3397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.r.l ([2675629753859316814] ++ tail) = some tail from by
      intro tail
      rfl) suffix3397
  | decide +kernel

theorem ok_root_4_2_10_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.r.r suffix3397 = some suffix3398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.l.v).add T4_2.r.r.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.l T4_2.r.r T5_10.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3398
  | decide +kernel

theorem ok_root_4_2_10_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.r.l suffix3398 = some suffix3399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.r.l ([3307660037417080898] ++ tail) = some tail from by
      intro tail
      rfl) suffix3399
  | decide +kernel

theorem ok_root_4_2_10_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.r.r suffix3399 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.l.v).add T5_10.r.r.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.l T5_10.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_4_2_10_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.r T5_10.r.l suffix3400 = some suffix3422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.l.l.v).add T3_4.l.r.v).add T4_2.r.r.v).add T5_10.r.l.v) T1_4.r.r T2_1.l.l T3_4.l.r T4_2.r.r T5_10.r.l ([0, 5, 1303, 1487, 1303, 1487, 3599501175822489842, 1487, 1303, 1487, 3915663905405277714, 1487, 1303, 1487, 5, 5, 5, 1303, 5, 5, 1303, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3422
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_01
