import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_09.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_2_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.l T4_2.r T5_10.l suffix6652 = some suffix6652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.l T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6652
  | decide +kernel

theorem ok_root_8_2_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.l T4_2.r T5_10.r suffix6652 = some suffix6653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.l T4_2.r T5_10.r ([2632753099501387782] ++ tail) = some tail from by
      intro tail
      rfl) suffix6653
  | decide +kernel

theorem ok_root_8_2_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.r T4_2.l T5_10.l suffix6653 = some suffix6654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.r T4_2.l T5_10.l ([7225981396366794] ++ tail) = some tail from by
      intro tail
      rfl) suffix6654
  | decide +kernel

theorem ok_root_8_2_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.r T4_2.l T5_10.r suffix6654 = some suffix6825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.r T4_2.l T5_10.r ([0, 8285807384105334, 0, 423196733784092678, 1125467390093967366, 1, 1, 90071210625118294, 837412996066369542, 1292109089015775238, 252192026711150598, 1, 18013676540604646, 630405949216002054, 8918928873492542, 909321348505083910, 756313418051194886, 1364043700934901766, 8725242852258254, 923, 450253455992000518, 1161522472480432134, 8496767469859694, 8910123938967782, 45035575253995662, 684352615337521158, 8355883843679346, 8698845748474478, 8865937524961726, 342272669532254222, 1579812085831376902, 7994951947388090, 8513663880708502, 1026238707786006534, 8479071756542654, 8153092211451282, 646781116900586858, 0, 923, 923, 923, 923, 923, 923, 923, 923, 80088425939989906, 89394692458271646, 8637685690372734, 216119670376591366, 7977952231224906, 923, 8496776260875158, 8954053149405414, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 332184452073690498, 923, 923, 923, 923, 923, 854566825231470926, 0, 927344659448672262, 1499072516395892742, 1, 1, 684317457020194822, 1346073257288343558, 1089482711423102982, 1571165062928072710, 288124384944738430, 909418187450986502, 1, 108006770949107990, 648376595094573062, 1089535444989652998, 540018264030384238, 599, 981308887859097606, 599, 923, 923, 819276024004341838, 599, 377668877812765454, 1563, 558058896132936006, 1008418326202290182, 206558454498726806, 243053298788151470, 386974861106352566, 783396683232227334, 7313873179293530, 0, 923, 923, 923, 923, 923, 923, 8601951638319886, 923, 7889836627760882, 923, 8382280913761402, 8769163237995086, 21, 8003945344259714, 8276607446234434, 8619483501998966, 923, 923, 923, 923, 843, 843, 923, 843, 923, 923, 923, 923, 923, 923, 7876685617985330, 923, 251172281617748838, 0, 468241440595013718, 1161566401581940742, 909470676414140422, 1454176991456813062, 324143827525308662, 954559148539805702, 1319192130841968646, 8874733793907182, 387308597262454838, 900525015408906246, 234186184145260782, 684510588865056774, 923, 923, 693210350090588366, 1292082855699009542, 80686071662334614, 923, 576143087928480086, 1125590381338988550, 44446434338018338, 923, 233896419897905710, 630327029535248502, 8355944333415634, 8777959573983878, 89807585741378214, 504252585298268422, 160735404575086450, 305052902530823586, 494885785158496526, 7735732874467250, 8470284936213422] ++ tail) = some tail from by
      intro tail
      rfl) suffix6825
  | decide +kernel

theorem ok_root_8_2_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.r T4_2.r T5_10.l suffix6825 = some suffix6825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.l T2_9.r T3_8.r T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6825
  | decide +kernel

theorem ok_root_8_2_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.r T4_2.r T5_10.r suffix6825 = some suffix6828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_9.r.v).add T3_8.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.l T2_9.r T3_8.r T4_2.r T5_10.r ([0, 2011915826479882246, 1633916820262948870] ++ tail) = some tail from by
      intro tail
      rfl) suffix6828
  | decide +kernel

theorem ok_root_8_2_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.l T4_2.l T5_10.l suffix6828 = some suffix6829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.l T4_2.l T5_10.l ([3242925982189851558] ++ tail) = some tail from by
      intro tail
      rfl) suffix6829
  | decide +kernel

theorem ok_root_8_2_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.l T4_2.l T5_10.r suffix6829 = some suffix6942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.l T4_2.l T5_10.r ([0, 3378192300111274686, 4004262527132524550, 3270919187573456902, 3361368591401115654, 3323735688353326114, 4264916928413737214, 3306679815759728646, 3500839236378992646, 2685381227230307506, 3270770013616357846, 2802984991796564270, 3073411405300752390, 0, 13, 923, 1488180190667782010, 1767403367665579394, 923, 923, 1344056206524045314, 923, 13, 923, 1371394463628687050, 923, 923, 1078625303460608130, 923, 923, 2072794920590735770, 923, 923, 1667638080003652306, 923, 13, 13, 13, 923, 923, 0, 923, 923, 923, 599, 923, 599, 599, 599, 923, 923, 1659686412524016778, 599, 923, 923, 923, 599, 923, 923, 2720860267948853330, 599, 923, 923, 923, 599, 923, 923, 2001018801462434042, 599, 923, 923, 923, 599, 2559746631604277830, 0, 599, 599, 1, 599, 599, 599, 599, 599, 1543340491020644462, 599, 1732684528059150342, 599, 599, 599, 599, 599, 2604597909450773430, 599, 599, 599, 599, 599, 1893548137654916570, 599, 599, 599, 599, 599, 599, 3224585482890922274, 3670441386120931370, 3517319897586439698, 4165837616636871662, 3535466442266240866, 2855458083408091674, 3395722637544581402, 2901074622642714434, 3670820722840442042] ++ tail) = some tail from by
      intro tail
      rfl) suffix6942
  | decide +kernel

theorem ok_root_8_2_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.l T4_2.r T5_10.l suffix6942 = some suffix6943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.l T4_2.r T5_10.l ([3635521908432293894] ++ tail) = some tail from by
      intro tail
      rfl) suffix6943
  | decide +kernel

theorem ok_root_8_2_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.l T4_2.r T5_10.r suffix6943 = some suffix6950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.l T4_2.r T5_10.r ([0, 3064272050585657350, 3199643187372867590, 2677358891267993606, 2902696295511842822, 4139590007240409094, 3806680770236395526] ++ tail) = some tail from by
      intro tail
      rfl) suffix6950
  | decide +kernel

theorem ok_root_8_2_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_10.l suffix6950 = some suffix6951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_10.l ([2801247437124851498] ++ tail) = some tail from by
      intro tail
      rfl) suffix6951
  | decide +kernel

theorem ok_root_8_2_10_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.l suffix6952 = some suffix6953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.l ([3053448886817826434] ++ tail) = some tail from by
      intro tail
      rfl) suffix6953
  | decide +kernel

theorem ok_root_8_2_10_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.r suffix6953 = some suffix6986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.r ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 599, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 599, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix6986
  | decide +kernel

theorem ok_root_8_2_10_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.l suffix6986 = some suffix6987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.l ([3333235324268212326] ++ tail) = some tail from by
      intro tail
      rfl) suffix6987
  | decide +kernel

theorem ok_root_8_2_10_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.r suffix6987 = some suffix6988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.r ([4607461943645114546] ++ tail) = some tail from by
      intro tail
      rfl) suffix6988
  | decide +kernel

theorem ok_root_8_2_10_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.l suffix6988 = some suffix7000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.l ([0, 923, 923, 923, 923, 1280460454258653506, 923, 843, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix7000
  | decide +kernel

theorem ok_root_8_2_10_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.r suffix7000 = some suffix7029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.r ([0, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 843, 843, 843, 843, 923, 923, 923, 923, 923, 923, 923, 923, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix7029
  | decide +kernel

theorem ok_root_8_2_10_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.l suffix7029 = some suffix7030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.l ([2999968264648053742] ++ tail) = some tail from by
      intro tail
      rfl) suffix7030
  | decide +kernel

theorem ok_root_8_2_10_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.r suffix7030 = some suffix7061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.r ([0, 3425120827465818118, 923, 2957300740288266246, 3299635278752858118, 3492639375779667974, 3988227920613023750, 3317711078223831046, 923, 923, 2498145182988001286, 2966501204364115974, 923, 923, 2426193013385011206, 2957581807243214854, 4553145462833751170, 923, 3834341703982956550, 4114038799853215750, 17, 4608207540095849594, 4267134455517077510, 923, 923, 2983470225817641134, 3663855317565104134, 923, 923, 2830365215924699662, 3744946181560877062] ++ tail) = some tail from by
      intro tail
      rfl) suffix7061
  | decide +kernel

theorem ok_root_8_2_10_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.l suffix7061 = some suffix7062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.l ([2013566429324961470] ++ tail) = some tail from by
      intro tail
      rfl) suffix7062
  | decide +kernel

theorem ok_root_8_2_10_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.r suffix7062 = some suffix7095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.r ([0, 923, 923, 923, 599, 923, 923, 923, 599, 923, 923, 923, 599, 923, 923, 923, 599, 923, 923, 923, 599, 923, 923, 923, 599, 923, 923, 923, 599, 923, 923, 923, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix7095
  | decide +kernel

theorem ok_root_8_2_10_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.l suffix7095 = some suffix7096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.l ([2208386696108741558] ++ tail) = some tail from by
      intro tail
      rfl) suffix7096
  | decide +kernel

theorem ok_root_8_2_10_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.r suffix7096 = some suffix7129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.r ([0, 599, 599, 599, 599, 923, 599, 1966905935344517126, 599, 599, 599, 599, 599, 923, 599, 1219621470536544382, 599, 599, 599, 599, 599, 923, 599, 2038076245257900414, 599, 599, 599, 599, 599, 923, 599, 599, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix7129
  | decide +kernel

theorem ok_root_8_2_10_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.l suffix7129 = some suffix7130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.l ([1170944162302077126] ++ tail) = some tail from by
      intro tail
      rfl) suffix7130
  | decide +kernel

theorem ok_root_8_2_10_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.r suffix7130 = some suffix7163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.r ([0, 843, 843, 923, 923, 843, 843, 843, 843, 843, 843, 923, 923, 843, 843, 843, 843, 843, 843, 923, 923, 843, 843, 843, 843, 843, 843, 923, 843, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix7163
  | decide +kernel

theorem ok_root_8_2_10_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.l suffix7163 = some suffix7164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.l ([1803000916710790642] ++ tail) = some tail from by
      intro tail
      rfl) suffix7164
  | decide +kernel

theorem ok_root_8_2_10_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.r suffix7164 = some suffix7197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.r ([0, 923, 923, 1831925412738887686, 599, 923, 843, 1705903685039476830, 923, 923, 599, 1107057739282354478, 599, 843, 843, 998988820152439262, 923, 923, 599, 1884988801781265054, 599, 843, 843, 1758905372472742838, 923, 923, 599, 923, 599, 843, 843, 1088124612471952850, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix7197
  | decide +kernel

theorem ok_root_8_2_10_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.l suffix7197 = some suffix7198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.l ([3080470002857986610] ++ tail) = some tail from by
      intro tail
      rfl) suffix7198
  | decide +kernel

theorem ok_root_8_2_10_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.r suffix7198 = some suffix7199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.l T5_10.r.r ([3535333028058474866] ++ tail) = some tail from by
      intro tail
      rfl) suffix7199
  | decide +kernel

theorem ok_root_8_2_10_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.l suffix7199 = some suffix7200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.l ([3332671909170935786] ++ tail) = some tail from by
      intro tail
      rfl) suffix7200
  | decide +kernel

theorem ok_root_8_2_10_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.r suffix7200 = some suffix7201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.l T3_8.r.l T4_2.l.r T5_10.r.r ([4003707476051117610] ++ tail) = some tail from by
      intro tail
      rfl) suffix7201
  | decide +kernel

theorem ok_root_8_2_10_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.l suffix7201 = some suffix7202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7202
  | decide +kernel

theorem ok_root_8_2_10_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.r suffix7202 = some suffix7203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.l T5_10.r.r ([3413735477518371482] ++ tail) = some tail from by
      intro tail
      rfl) suffix7203
  | decide +kernel

theorem ok_root_8_2_10_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.l suffix7203 = some suffix7204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.l ([3152527511834786210] ++ tail) = some tail from by
      intro tail
      rfl) suffix7204
  | decide +kernel

theorem ok_root_8_2_10_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.r suffix7204 = some suffix7205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.l T3_8.r.r T4_2.l.r T5_10.r.r ([3841577348417341514] ++ tail) = some tail from by
      intro tail
      rfl) suffix7205
  | decide +kernel

theorem ok_root_8_2_10_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.l suffix7205 = some suffix7206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.l ([2630110847548914586] ++ tail) = some tail from by
      intro tail
      rfl) suffix7206
  | decide +kernel

theorem ok_root_8_2_10_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.r suffix7206 = some suffix7239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.l T5_10.r.r ([0, 923, 923, 923, 599, 923, 923, 923, 923, 923, 923, 923, 599, 923, 923, 923, 599, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix7239
  | decide +kernel

theorem ok_root_8_2_10_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.l suffix7239 = some suffix7240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.l ([2702678744685992178] ++ tail) = some tail from by
      intro tail
      rfl) suffix7240
  | decide +kernel

theorem ok_root_8_2_10_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.r suffix7240 = some suffix7273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.r T3_8.r.l T4_2.l.r T5_10.r.r ([0, 923, 599, 2487007339799099322, 599, 923, 599, 2369808196480120994, 599, 923, 599, 599, 599, 923, 599, 1685995526727719210, 599, 2720182659070303694, 599, 2657370068614585382, 599, 2648124944806882870, 923, 2585162941020380438, 599, 2207273988232191406, 599, 2090672979674700714, 599, 923, 599, 1991514623052094550, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix7273
  | decide +kernel

theorem ok_root_8_2_10_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.l suffix7273 = some suffix7274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.l ([2395923349282659518] ++ tail) = some tail from by
      intro tail
      rfl) suffix7274
  | decide +kernel

theorem ok_root_8_2_10_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.r suffix7274 = some suffix7303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.l T5_10.r.r ([0, 923, 923, 923, 923, 843, 843, 843, 843, 923, 843, 923, 923, 843, 843, 843, 843, 923, 923, 923, 843, 923, 923, 923, 923, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix7303
  | decide +kernel

theorem ok_root_8_2_10_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.l suffix7303 = some suffix7304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.l ([2441311430654302946] ++ tail) = some tail from by
      intro tail
      rfl) suffix7304
  | decide +kernel

theorem ok_root_8_2_10_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.r suffix7304 = some suffix7337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.l.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.r T2_9.l.r T3_8.r.r T4_2.l.r T5_10.r.r ([0, 923, 923, 2225604987461835162, 599, 923, 843, 2099495204305246842, 923, 923, 599, 1541862703583205834, 599, 843, 843, 1433776209505819226, 923, 923, 923, 2495002910275263974, 3296642582881487942, 17, 923, 2413937945251053166, 3197563219356142830, 923, 923, 1892356266454629630, 599, 923, 843, 1784181914534559158, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix7337
  | decide +kernel

theorem ok_root_8_2_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.r T4_2.l T5_10.r suffix6951 = some suffix7337 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_9.l T3_8.r T4_2.l T5_10.r suffix6952 = some suffix7337
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7197)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7061)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6988)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6986)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6953)
            · exact ok_root_8_2_10_b21_b0
            · exact ok_root_8_2_10_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6987)
            · exact ok_root_8_2_10_b21_b2
            · exact ok_root_8_2_10_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7029)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7000)
            · exact ok_root_8_2_10_b21_b4
            · exact ok_root_8_2_10_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7030)
            · exact ok_root_8_2_10_b21_b6
            · exact ok_root_8_2_10_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7129)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7062)
            · exact ok_root_8_2_10_b21_b8
            · exact ok_root_8_2_10_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7096)
            · exact ok_root_8_2_10_b21_b10
            · exact ok_root_8_2_10_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7130)
            · exact ok_root_8_2_10_b21_b12
            · exact ok_root_8_2_10_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7164)
            · exact ok_root_8_2_10_b21_b14
            · exact ok_root_8_2_10_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7205)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7201)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7198)
            · exact ok_root_8_2_10_b21_b16
            · exact ok_root_8_2_10_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
            · exact ok_root_8_2_10_b21_b18
            · exact ok_root_8_2_10_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7202)
            · exact ok_root_8_2_10_b21_b20
            · exact ok_root_8_2_10_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
            · exact ok_root_8_2_10_b21_b22
            · exact ok_root_8_2_10_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7206)
            · exact ok_root_8_2_10_b21_b24
            · exact ok_root_8_2_10_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7240)
            · exact ok_root_8_2_10_b21_b26
            · exact ok_root_8_2_10_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7274)
            · exact ok_root_8_2_10_b21_b28
            · exact ok_root_8_2_10_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7304)
            · exact ok_root_8_2_10_b21_b30
            · exact ok_root_8_2_10_b21_b31

theorem ok_root_8_2_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_10.l suffix7337 = some suffix7338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_10.l ([3243725834745287654] ++ tail) = some tail from by
      intro tail
      rfl) suffix7338
  | decide +kernel

theorem ok_root_8_2_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_10.r suffix7338 = some suffix7361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.l.v).add T3_8.r.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.l T3_8.r T4_2.r T5_10.r ([0, 3046213603277213702, 3280725272455479302, 2902089271392014774, 3442845582355931142, 3218079025865392134, 2398205971672338710, 2839742477665107974, 2830946178526380038, 2092013612792042302, 2731778931749089350, 2759090602930704390, 3643675740609713170, 4607489032091234414, 3449994035828102810, 4508356264992813966, 3906135991065014798, 2694563859687020122, 3608521862729962086, 3388663028265259278, 2478382006652639210, 3360823260563379490, 3190592077318632238] ++ tail) = some tail from by
      intro tail
      rfl) suffix7361
  | decide +kernel

theorem ok_root_8_2_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_10.l suffix7361 = some suffix7362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_10.l ([2559570477374772994] ++ tail) = some tail from by
      intro tail
      rfl) suffix7362
  | decide +kernel

theorem ok_root_8_2_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_10.r suffix7362 = some suffix7430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.l.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.l T4_2.l T5_10.r ([0, 2136522614754702914, 2487820977507058786, 2632463932212244566, 1785215455599392666, 0, 1563, 923, 1563, 1563, 923, 923, 923, 599, 1563, 1563, 1563, 1563, 1563, 923, 1563, 1563, 13, 1563, 1578120241224399194, 1563, 923, 923, 923, 599, 1563, 1563, 13, 923, 13, 1563, 1911808827183920290, 0, 1183070112673002326, 599, 599, 989459309203084246, 599, 1088903281595388350, 599, 1563, 791318508985128314, 1563, 599, 1497530437541803778, 599, 1353406453381298066, 599, 1326824566286194010, 599, 1563, 1096912380820060210, 599, 599, 1533550437679806354, 1669168600851846218, 2847260124233418842, 2261809765338921618, 3410627891678713742, 2316349897902659666, 2730566757101459114, 2037197131492342394, 2109720919340546050] ++ tail) = some tail from by
      intro tail
      rfl) suffix7430
  | decide +kernel

theorem ok_root_8_2_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_10.l suffix7430 = some suffix7430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7430
  | decide +kernel

theorem ok_root_8_2_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_10.r suffix7430 = some suffix7431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.l.v).add T4_2.r.v).add T5_10.r.v) T1_6.r T2_9.r T3_8.l T4_2.r T5_10.r ([3280823528395378958] ++ tail) = some tail from by
      intro tail
      rfl) suffix7431
  | decide +kernel

theorem ok_root_8_2_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.r T4_2.l T5_10.l suffix7431 = some suffix7432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_9.r.v).add T3_8.r.v).add T4_2.l.v).add T5_10.l.v) T1_6.r T2_9.r T3_8.r T4_2.l T5_10.l ([1757947026823191074] ++ tail) = some tail from by
      intro tail
      rfl) suffix7432
  | decide +kernel

theorem ok_root_8_2_10_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_10.r.l suffix7433 = some suffix7434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_10.r.l ([1343827507887495450] ++ tail) = some tail from by
      intro tail
      rfl) suffix7434
  | decide +kernel

theorem ok_root_8_2_10_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_10.r.r suffix7434 = some suffix7467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.l T5_10.r.r ([0, 923, 923, 923, 599, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 923, 599, 923, 923, 923, 599, 923, 923, 923, 923, 923, 923, 923, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix7467
  | decide +kernel

theorem ok_root_8_2_10_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_10.r.l suffix7467 = some suffix7468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_10.r.l ([1506519942105667114] ++ tail) = some tail from by
      intro tail
      rfl) suffix7468
  | decide +kernel

theorem ok_root_8_2_10_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_10.r.r suffix7468 = some suffix7501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.l T4_2.l.r T5_10.r.r ([0, 923, 599, 926835207565218350, 599, 923, 599, 764758328860480166, 599, 629206497422743034, 599, 782605687132787770, 599, 467094477278811770, 923, 629518458438030490, 599, 923, 599, 599, 599, 923, 599, 1043159267990836810, 599, 952805988853995690, 599, 998184861346830050, 599, 923, 599, 863103235060143938, 599] ++ tail) = some tail from by
      intro tail
      rfl) suffix7501
  | decide +kernel

theorem ok_root_8_2_10_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_10.r.l suffix7501 = some suffix7502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_10.r.l ([825860774408100570] ++ tail) = some tail from by
      intro tail
      rfl) suffix7502
  | decide +kernel

theorem ok_root_8_2_10_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_10.r.r suffix7502 = some suffix7535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.l T5_10.r.r ([0, 923, 923, 923, 923, 843, 843, 843, 843, 923, 923, 923, 923, 843, 843, 923, 843, 923, 843, 923, 923, 843, 843, 843, 843, 923, 923, 923, 923, 843, 843, 843, 843] ++ tail) = some tail from by
      intro tail
      rfl) suffix7535
  | decide +kernel

theorem ok_root_8_2_10_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_10.r.l suffix7535 = some suffix7536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_10.r.l ([1114724169234257890] ++ tail) = some tail from by
      intro tail
      rfl) suffix7536
  | decide +kernel

theorem ok_root_8_2_10_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_10.r.r suffix7536 = some suffix7569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.l T3_8.r.r T4_2.l.r T5_10.r.r ([0, 923, 923, 620687052563813150, 599, 923, 843, 485614170830541726, 923, 923, 923, 485438420399691010, 485886892697457262, 169892026173626202, 923, 350365581616092514, 332799621044638454, 923, 599, 908077607361189562, 599, 843, 843, 782003137396348714, 923, 923, 923, 728021608781846426, 599, 923, 843, 601938385665267698, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix7569
  | decide +kernel

theorem ok_root_8_2_10_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_10.r.l suffix7569 = some suffix7570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_10.r.l ([817486893557275146] ++ tail) = some tail from by
      intro tail
      rfl) suffix7570
  | decide +kernel

theorem ok_root_8_2_10_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_10.r.r suffix7570 = some suffix7571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.l T5_10.r.r ([1024678864284768546] ++ tail) = some tail from by
      intro tail
      rfl) suffix7571
  | decide +kernel

theorem ok_root_8_2_10_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_10.r.l suffix7571 = some suffix7571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7571
  | decide +kernel

theorem ok_root_8_2_10_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_10.r.r suffix7571 = some suffix7572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.l T4_2.l.r T5_10.r.r ([1142352997708223938] ++ tail) = some tail from by
      intro tail
      rfl) suffix7572
  | decide +kernel

theorem ok_root_8_2_10_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_10.r.l suffix7572 = some suffix7573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_10.r.l ([286097322075732834] ++ tail) = some tail from by
      intro tail
      rfl) suffix7573
  | decide +kernel

theorem ok_root_8_2_10_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_10.r.r suffix7573 = some suffix7574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.l T5_10.r.r ([376195702541867754] ++ tail) = some tail from by
      intro tail
      rfl) suffix7574
  | decide +kernel

theorem ok_root_8_2_10_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_10.r.l suffix7574 = some suffix7575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_10.r.l ([718820757982943498] ++ tail) = some tail from by
      intro tail
      rfl) suffix7575
  | decide +kernel

theorem ok_root_8_2_10_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_10.r.r suffix7575 = some suffix7576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_2.l.r.v).add T5_10.r.r.v) T1_6.r.l T2_9.r.r T3_8.r.r T4_2.l.r T5_10.r.r ([619996816154302370] ++ tail) = some tail from by
      intro tail
      rfl) suffix7576
  | decide +kernel

theorem ok_root_8_2_10_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_10.r.l suffix7576 = some suffix7577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_10.r.l ([1946452238424079338] ++ tail) = some tail from by
      intro tail
      rfl) suffix7577
  | decide +kernel

theorem ok_root_8_2_10_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_10.r.r suffix7577 = some suffix7608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.l.v).add T5_10.r.r.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.l T5_10.r.r ([0, 923, 923, 923, 599, 923, 923, 923, 923, 923, 923, 13, 923, 923, 923, 923, 923, 923, 923, 1919210737546067598, 923, 923, 923, 923, 923, 923, 1847355453488332406, 923, 923, 1514335372044795446, 923] ++ tail) = some tail from by
      intro tail
      rfl) suffix7608
  | decide +kernel

theorem ok_root_8_2_10_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.r T5_10.r.l suffix7608 = some suffix7609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_2.l.r.v).add T5_10.r.l.v) T1_6.r.r T2_9.r.l T3_8.r.l T4_2.l.r T5_10.r.l ([2028101809364539810] ++ tail) = some tail from by
      intro tail
      rfl) suffix7609
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_09
