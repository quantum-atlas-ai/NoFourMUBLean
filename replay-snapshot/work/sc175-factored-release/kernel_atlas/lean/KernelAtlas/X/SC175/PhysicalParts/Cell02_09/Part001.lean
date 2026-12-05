import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_09.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_1_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_9.r T3_8.l T4_1.r T5_2.l suffix1269 = some suffix1415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_9.r T3_8.l T4_1.r T5_2.l ([0, 4610103140519700002, 21, 4375713237784160074, 4608968660388095266, 4610767364639521282, 21, 4448452527998929570, 4609540474318714986, 4610428913437377238, 4609277420936011838, 0, 4609759827367110122, 21, 4564626928183928386, 4609047550699717762, 4583432974058395794, 4609724874805593730, 21, 4403095475118540962, 4609627937553139394, 21, 4609751143002301446, 4608951163161444798, 4609610173808059466, 4608827811876913702, 4609205888972506022, 4610731674220922722, 4609369417186305038, 4610472215690970962, 21, 4394281789717645202, 4609184128187114666, 4475197049747474306, 4609742312574272954, 0, 21, 21, 21, 1499, 1499, 1499, 1499, 21, 21, 4428170007261667406, 21, 4302025134151008542, 3968486598238077182, 21, 4608801947357135374, 1039, 21, 21, 4608678604662530654, 1499, 4609126973176120302, 21, 4376126654198326522, 4609601893153014398, 4610227508088882654, 0, 21, 21, 21, 21, 1039, 21, 1039, 1039, 1039, 1039, 4610996526637414858, 1039, 1039, 1039, 1039, 1039, 4611163171767527250, 21, 0, 4386017859269802906, 4610489944971655554, 4457767590601349786, 21, 4223624390216915786, 4601368207738829218, 4313458888697256554, 4601297839246252338, 3936141955654376966, 4566381746345794870, 4611048315961015242, 4026204877407002150, 4367950684206144702, 4187903456151436438, 4448734003067329418, 4188343414696180634, 4609734609199650094, 4494121842676374098, 4610542773178562634, 1103, 1103, 4313713975101422114, 4610445827378133098, 9, 1039, 4035221164779035886, 4611461766168599522, 1103, 1103, 4134300064699563278, 4449085846343719834, 0, 1499, 1039, 21, 1499, 1499, 21, 1499, 1039, 1039, 21, 1039, 91, 91, 4610287652372462042, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 91, 1039, 1039, 4421817958428575770, 4610147293051569610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1415
  | decide +kernel

theorem ok_root_8_1_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_9.r T3_8.l T4_1.r T5_2.r suffix1415 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.l.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_9.r T3_8.l T4_1.r T5_2.r ([0, 21, 21, 4608564868995143242, 4185200863261646854, 4373933881466806278, 4608992804945208250, 0, 1499, 21, 1499, 1499, 1499, 1039, 21, 91, 1499, 1039, 21, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 1039, 91, 1039, 1039, 1039, 4607585179145691350, 4609285993928893350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_8_1_2_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.l suffix1452 = some suffix1458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1458
  | decide +kernel

theorem ok_root_8_1_2_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.r suffix1458 = some suffix1459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.r ([3535331430558394782] ++ tail) = some tail from by
      intro tail
      rfl) suffix1459
  | decide +kernel

theorem ok_root_8_1_2_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.l suffix1459 = some suffix1460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.l ([4027203235444087522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1460
  | decide +kernel

theorem ok_root_8_1_2_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.r suffix1460 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.r ([4607345604311288006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

theorem ok_root_8_1_2_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.l suffix1461 = some suffix1462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.l ([3279047146836200282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1462
  | decide +kernel

theorem ok_root_8_1_2_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.r suffix1462 = some suffix1463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.r ([3080468178818992258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1463
  | decide +kernel

theorem ok_root_8_1_2_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.l suffix1463 = some suffix1464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.l ([3528183287210215802] ++ tail) = some tail from by
      intro tail
      rfl) suffix1464
  | decide +kernel

theorem ok_root_8_1_2_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.r suffix1464 = some suffix1465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.r ([4337146769635870746] ++ tail) = some tail from by
      intro tail
      rfl) suffix1465
  | decide +kernel

theorem ok_root_8_1_2_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.l suffix1465 = some suffix1485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.l ([0, 1103, 1103, 91, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 91, 1103, 1103, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1485
  | decide +kernel

theorem ok_root_8_1_2_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.r suffix1485 = some suffix1516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.r ([0, 17, 17, 4336971776885837114, 17, 1103, 1583, 91, 91, 91, 91, 4320430222098481150, 1583, 91, 91, 1103, 17, 91, 91, 1103, 1583, 1103, 1103, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1516
  | decide +kernel

theorem ok_root_8_1_2_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.l suffix1516 = some suffix1538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.l ([0, 1103, 4411829995614993090, 91, 4259226577109810334, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 91, 1103, 91, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1538
  | decide +kernel

theorem ok_root_8_1_2_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.r suffix1538 = some suffix1571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.r ([0, 4609012365777475930, 4608208039345854266, 4609355275899189578, 21, 4608941825364662690, 4608137507485210522, 4609302344814541186, 4608678243615987698, 91, 91, 91, 91, 91, 91, 4510768450045999970, 91, 91, 91, 1103, 1499, 1103, 1103, 1103, 4608414498457421530, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1571
  | decide +kernel

theorem ok_root_8_1_2_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.l suffix1571 = some suffix1572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.l ([2938123928253853694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1572
  | decide +kernel

theorem ok_root_8_1_2_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.r suffix1572 = some suffix1580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.r ([0, 1103, 1103, 1103, 1583, 1103, 91, 1583] ++ tail) = some tail from by
      intro tail
      rfl) suffix1580
  | decide +kernel

theorem ok_root_8_1_2_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.l suffix1580 = some suffix1581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.l ([3095243985462640582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1581
  | decide +kernel

theorem ok_root_8_1_2_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.r suffix1581 = some suffix1582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.r ([3864260010714849122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1582
  | decide +kernel

theorem ok_root_8_1_2_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.l suffix1582 = some suffix1595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1595
  | decide +kernel

theorem ok_root_8_1_2_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.r suffix1595 = some suffix1609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.r.l T4_1.l.l T5_2.l.r ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1609
  | decide +kernel

theorem ok_root_8_1_2_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.l suffix1609 = some suffix1638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1638
  | decide +kernel

theorem ok_root_8_1_2_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.r suffix1638 = some suffix1668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.r.l T4_1.l.r T5_2.l.r ([0, 1103, 3395914225856938518, 4139605267905979094, 3851129116545819246, 1103, 1103, 1103, 1103, 1103, 1499, 1103, 1103, 1103, 1103, 1103, 2900378010394624214, 1103, 3441187622153011518, 1103, 1103, 3387100360260116958, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1668
  | decide +kernel

theorem ok_root_8_1_2_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.l suffix1668 = some suffix1669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.l ([1567803820530989330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1669
  | decide +kernel

theorem ok_root_8_1_2_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.r suffix1669 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.r.r T4_1.l.l T5_2.l.r ([2324003941513165178] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_8_1_2_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.l suffix1670 = some suffix1677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1677
  | decide +kernel

theorem ok_root_8_1_2_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.r suffix1677 = some suffix1678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.l.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.l T3_8.r.r T4_1.l.r T5_2.l.r ([3094039329912125642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1678
  | decide +kernel

theorem ok_root_8_1_2_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.l suffix1678 = some suffix1707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 91, 1103, 1103, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1707
  | decide +kernel

theorem ok_root_8_1_2_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.r suffix1707 = some suffix1740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.r.l T4_1.l.l T5_2.l.r ([0, 1103, 1103, 91, 91, 1103, 1103, 1103, 1103, 91, 91, 91, 91, 91, 91, 91, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 91, 91, 91, 1103, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1740
  | decide +kernel

theorem ok_root_8_1_2_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.l suffix1740 = some suffix1773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 91, 1103, 91, 1103, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 91, 1103, 91, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1773
  | decide +kernel

theorem ok_root_8_1_2_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.r suffix1773 = some suffix1806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.l.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.r.l T4_1.l.r T5_2.l.r ([0, 91, 91, 1103, 91, 1103, 91, 1103, 1103, 91, 91, 91, 91, 91, 91, 91, 91, 1103, 91, 1103, 1103, 1103, 1103, 1103, 1103, 91, 91, 91, 91, 91, 91, 91, 91] ++ tail) = some tail from by
      intro tail
      rfl) suffix1806
  | decide +kernel

theorem ok_root_8_1_2_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.l suffix1806 = some suffix1813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1813
  | decide +kernel

theorem ok_root_8_1_2_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.r suffix1813 = some suffix1837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.r.r T4_1.l.l T5_2.l.r ([0, 1103, 1103, 1103, 1103, 1103, 1103, 91, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1837
  | decide +kernel

theorem ok_root_8_1_2_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.l suffix1837 = some suffix1862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.l ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1862
  | decide +kernel

theorem ok_root_8_1_2_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.r suffix1862 = some suffix1895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_9.r.r.v).add T3_8.r.r.v).add T4_1.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_9.r.r T3_8.r.r T4_1.l.r T5_2.l.r ([0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 91, 91, 91, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 91, 91, 91, 91, 1103, 1103, 1103, 1103] ++ tail) = some tail from by
      intro tail
      rfl) suffix1895
  | decide +kernel

theorem ok_root_8_1_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.l.v) T1_2.r T2_9.r T3_8.r T4_1.l T5_2.l suffix1451 = some suffix1895 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_9.r T3_8.r T4_1.l T5_2.l suffix1452 = some suffix1895
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1582)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1465)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1458)
            · exact ok_root_8_1_2_b28_b0
            · exact ok_root_8_1_2_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
            · exact ok_root_8_1_2_b28_b2
            · exact ok_root_8_1_2_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1462)
            · exact ok_root_8_1_2_b28_b4
            · exact ok_root_8_1_2_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1464)
            · exact ok_root_8_1_2_b28_b6
            · exact ok_root_8_1_2_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1571)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1485)
            · exact ok_root_8_1_2_b28_b8
            · exact ok_root_8_1_2_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1538)
            · exact ok_root_8_1_2_b28_b10
            · exact ok_root_8_1_2_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
            · exact ok_root_8_1_2_b28_b12
            · exact ok_root_8_1_2_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1581)
            · exact ok_root_8_1_2_b28_b14
            · exact ok_root_8_1_2_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1678)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1595)
            · exact ok_root_8_1_2_b28_b16
            · exact ok_root_8_1_2_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1638)
            · exact ok_root_8_1_2_b28_b18
            · exact ok_root_8_1_2_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1669)
            · exact ok_root_8_1_2_b28_b20
            · exact ok_root_8_1_2_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
            · exact ok_root_8_1_2_b28_b22
            · exact ok_root_8_1_2_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1707)
            · exact ok_root_8_1_2_b28_b24
            · exact ok_root_8_1_2_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1773)
            · exact ok_root_8_1_2_b28_b26
            · exact ok_root_8_1_2_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1813)
            · exact ok_root_8_1_2_b28_b28
            · exact ok_root_8_1_2_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1862)
            · exact ok_root_8_1_2_b28_b30
            · exact ok_root_8_1_2_b28_b31

theorem ok_root_8_1_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_9.r T3_8.r T4_1.l T5_2.r suffix1895 = some suffix2038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.l.v).add T5_2.r.v) T1_2.r T2_9.r T3_8.r T4_1.l T5_2.r ([0, 17, 3985691833221915962, 17, 0, 17, 91, 17, 17, 1583, 91, 91, 91, 91, 0, 17, 21, 17, 91, 17, 91, 21, 91, 17, 4608537781013755922, 4130026949669585978, 17, 1499, 4229308391481574382, 1583, 4517740476477162802, 17, 91, 91, 91, 91, 91, 91, 91, 91, 3823562847688263250, 17, 3895619118050642806, 17, 17, 3481289224679334574, 17, 17, 3197562164653614274, 0, 17, 1583, 91, 91, 91, 91, 91, 91, 17, 2089678086335377966, 17, 1103, 91, 17, 91, 91, 1583, 91, 91, 17, 0, 91, 17, 1499, 1499, 1583, 17, 1499, 3841858352327729998, 91, 91, 91, 91, 91, 91, 91, 91, 1499, 2918339915654144414, 1499, 1499, 1103, 17, 1103, 3413876071146414606, 91, 91, 91, 91, 91, 91, 91, 91, 3377706922607109194, 0, 91, 1583, 1103, 1103, 91, 1583, 1103, 0, 1103, 1583, 1583, 1583, 1583, 1583, 91, 91, 91, 91, 1103, 1583, 1103, 1583, 1103, 1583, 1103, 3359806392849629862, 1103, 1103, 1583, 91, 91, 91, 91, 1103, 1583, 91, 1583, 3134512302202611146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2038
  | decide +kernel

theorem ok_root_8_1_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_9.r T3_8.r T4_1.r T5_2.l suffix2038 = some suffix2203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.l.v) T1_2.r T2_9.r T3_8.r T4_1.r T5_2.l ([0, 3898111775142078530, 4608783332859758194, 4086365758821230554, 3907655535349336730, 4609399101544413554, 4393674860036806890, 13, 4086858339480537594, 0, 4608968205582968050, 1103, 1103, 4555663709377210202, 1103, 4402303827791594746, 4608704443404108446, 1103, 1103, 1103, 4303893138282686394, 4609662950319605258, 1103, 1103, 4447445377080469122, 0, 4608370501232444246, 4608862927302477114, 1499, 4609205828699948522, 21, 1103, 4545148737262396442, 4609161685101602378, 4608669465047196914, 4202910650602611174, 3905400916003602846, 4608607961342427782, 4112803362013987494, 3851331229116891710, 1103, 1499, 4609056424152400978, 4608476294808068774, 1103, 1103, 4608994662623372482, 4599416147263628078, 3880431628167579282, 4510372626830214150, 3452158655135524770, 4059150647304684898, 3978842317575333394, 0, 1103, 1103, 13, 4439036311383161154, 1103, 1103, 13, 1103, 1103, 4079597163029183534, 4304442893324131154, 1103, 1103, 1103, 1103, 1103, 4160362889612429818, 4457165059009812626, 1103, 1103, 1103, 1103, 1103, 1103, 4007900208339688590, 1103, 1103, 635, 1103, 635, 0, 1103, 1499, 4609671900863240138, 1499, 1103, 1103, 4609627748691744786, 4609082769330378386, 91, 91, 4610225908056873474, 1499, 91, 91, 4475021127953578506, 4609557628996728954, 1103, 1039, 4609636802432648858, 1039, 1103, 1103, 1103, 4608898180427498770, 91, 91, 1039, 1039, 91, 91, 635, 635, 3880933004789991626, 4510935576057448178, 0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 635, 635, 635, 0, 1103, 1103, 13, 4609047421816665842, 1103, 1103, 13, 1103, 91, 635, 4609522272918255810, 1103, 1103, 1103, 4537420612562090234, 1103, 1103, 635, 1103, 1103, 1103, 1103, 1103, 635, 91, 635, 635, 635, 635, 635, 635, 13, 3961267723200645146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2203
  | decide +kernel

theorem ok_root_8_1_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_9.r T3_8.r T4_1.r T5_2.r suffix2203 = some suffix2284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_9.r.v).add T3_8.r.v).add T4_1.r.v).add T5_2.r.v) T1_2.r T2_9.r T3_8.r T4_1.r T5_2.r ([0, 4607865069371909290, 4608370869911033690, 4607522807663703458, 4608172408372689042, 4526272910046779114, 4364574383560294742, 4608669739984314854, 4049242888324965294, 4572473241890505606, 0, 1499, 1499, 1499, 21, 1499, 4220494525884777374, 4608564169612010794, 21, 91, 91, 1499, 21, 91, 91, 4608986261389874906, 4608467661671527778, 1039, 1499, 1039, 1039, 1499, 3860083788350341742, 4608304874123510622, 4265741551081661126, 91, 91, 1039, 1039, 91, 91, 91, 1039, 4445191357792199270, 4609127136250422458, 4608353832187052782, 0, 4499954557343024354, 4175440834345829410, 4608537626764469658, 4527055431613514866, 4427879259449943402, 4130387142806889634, 4608502287823906306, 91, 91, 4608950922457708346, 4608432331320890826, 1583, 1583, 4608924379626952594, 4608405788473357874, 1103, 3815021300718371582, 4545227953639113726, 4220687850952778582, 1103, 3760951622421595022, 4473152647156098194, 4175634150823896038, 91, 91, 635, 4581125066960577578, 1103, 1583, 635, 4509058547980649666, 4102864657366746218, 4608976984487454226, 4608146647511385146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2284
  | decide +kernel

theorem ok_root_8_1_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_9.v).add T3_8.v).add T4_1.v).add T5_2.v) T1_2 T2_9 T3_8 T4_1 T5_2 suffix446 = some suffix2284 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_9 T3_8 T4_1 T5_2 suffix447 = some suffix2284
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix488)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix452)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix450)
            · exact ok_root_8_1_2_b0
            · exact ok_root_8_1_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix451)
            · exact ok_root_8_1_2_b2
            · exact ok_root_8_1_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix452)
            · exact ok_root_8_1_2_b4
            · exact ok_root_8_1_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix452)
            · exact ok_root_8_1_2_b6
            · exact ok_root_8_1_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix474)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix469)
            · exact ok_root_8_1_2_b8
            · exact ok_root_8_1_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
            · exact ok_root_8_1_2_b10
            · exact ok_root_8_1_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix483)
            · exact ok_root_8_1_2_b12
            · exact ok_root_8_1_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix487)
            · exact ok_root_8_1_2_b14
            · exact ok_root_8_1_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix508)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix506)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix505)
            · exact ok_root_8_1_2_b16
            · exact ok_root_8_1_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix507)
            · exact ok_root_8_1_2_b18
            · exact ok_root_8_1_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
            · exact ok_root_8_1_2_b20
            · exact ok_root_8_1_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
            · exact ok_root_8_1_2_b22
            · exact ok_root_8_1_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
            · exact ok_root_8_1_2_b24
            · exact ok_root_8_1_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1415)
            · exact ok_root_8_1_2_b26
            · exact ok_root_8_1_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1895)
            · exact ok_root_8_1_2_b28
            · exact ok_root_8_1_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2203)
            · exact ok_root_8_1_2_b30
            · exact ok_root_8_1_2_b31

theorem ok_root_8_1_3 : run_root_8_1 T5_3 suffix2284 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_3 ([0, 3544340486017672586, 3062455025266624426, 3994699899665433834] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_8_1_4 : run_root_8_1 T5_4 suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_8_1_5 : run_root_8_1 T5_5 suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_8_1_6 : run_root_8_1 T5_6 suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_8_1_7 : run_root_8_1 T5_7 suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_8_1_8 : run_root_8_1 T5_8 suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_8_1_9 : run_root_8_1 T5_9 suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_8_1_10 : run_root_8_1 T5_10 suffix2288 = some suffix2288 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2288
  | decide +kernel

theorem ok_root_8_1_11 : run_root_8_1 T5_11 suffix2288 = some suffix2289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_11 ([1994131469109127546] ++ tail) = some tail from by
      intro tail
      rfl) suffix2289
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix368 = some suffix2289 := by
  have h12 : allH [] run_root_8_1 suffix2289 = some suffix2289 := rfl
  have h11 := prepend (f := run_root_8_1) ok_root_8_1_11 h12
  have h10 := prepend (f := run_root_8_1) ok_root_8_1_10 h11
  have h9 := prepend (f := run_root_8_1) ok_root_8_1_9 h10
  have h8 := prepend (f := run_root_8_1) ok_root_8_1_8 h9
  have h7 := prepend (f := run_root_8_1) ok_root_8_1_7 h8
  have h6 := prepend (f := run_root_8_1) ok_root_8_1_6 h7
  have h5 := prepend (f := run_root_8_1) ok_root_8_1_5 h6
  have h4 := prepend (f := run_root_8_1) ok_root_8_1_4 h5
  have h3 := prepend (f := run_root_8_1) ok_root_8_1_3 h4
  have h2 := prepend (f := run_root_8_1) ok_root_8_1_2 h3
  have h1 := prepend (f := run_root_8_1) ok_root_8_1_1 h2
  have h0 := prepend (f := run_root_8_1) ok_root_8_1_0 h1
  exact h0

theorem ok_root_8_2 : run_root_8 T4_2 suffix2289 = some suffix2294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 0, 4610898800458466230, 3434698410234546066, 4519617320696808538] ++ tail) = some tail from by
      intro tail
      rfl) suffix2294
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix2294 = some suffix2294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2294
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix2294 = some suffix2294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2294
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix2294 = some suffix2294 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2294
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix2294 = some suffix2296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 3713745664597242926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2296
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix2296 = some suffix2298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([3610250833007433794, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2298
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix2298 = some suffix2298 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2298
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix2298 = some suffix2301 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2301
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix2301 = some suffix2328 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([0, 0, 2053648639982578594, 1639317431256362102, 1630310558728924254, 842180623993998718, 17, 17, 1558252638298926254, 1963576707221031958, 2017620246757067846, 1396123472335113470, 1837475900927421494, 17, 923245425788677350, 1450166590487268470, 0, 968280992255675886, 4977114372042262, 887216242428161462, 1540238316302576902, 436856786040262246, 1360094323271691486, 4810160369815038, 17, 626007953117785542, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2328
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix2328 = some suffix2348 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([3224980278446644366, 0, 0, 0, 941260310026874254, 4959982011125206, 887216620460330430, 328770966770798262, 5549775500795350, 1306051497348861254, 4872012449246590, 472885931382951382, 0, 5887501250309198, 5470004684344614, 21, 364799226927820358, 5320479684668694, 436856812233330206, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2348
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix295 = some suffix2348 := by
  have h12 : allH [] run_root_8 suffix2348 = some suffix2348 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_9.v).add T3_9.v).add v.v) T1_2 T2_9 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix2348 = some suffix2351 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([0, 0, 1756410565949893670] ++ tail) = some tail from by
      intro tail
      rfl) suffix2351
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix2351 = some suffix2434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 2389414695404624594, 0, 0, 3734508843684260818, 3071468724120684370, 1432151358906104634, 2425337939441126438, 0, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 1103, 0, 3760511160346544618, 17, 0, 1583, 1583, 1583, 1103, 1103, 1583, 1103, 1583, 1103, 1583, 1583, 1103, 1583, 17, 2684151351799515450, 0, 3599765893034633002, 13, 0, 1103, 1103, 13, 1103, 1103, 13, 1103, 1103, 635, 635, 1103, 13, 13, 13, 0, 4445910459678345650, 3778965045973886354, 0, 1583, 1583, 4608889040703174634, 4608370458122729114, 3896261363036382394, 3715889143379559442, 4401077349263017250, 4121573260030215266, 1103, 1583, 4608634031575205562, 4436983250087568722, 1583, 1583, 4608554686450075418, 4364907969374365138, 3823605986860172842, 4158572886608013202, 4382895919475271146, 3689006801339984138, 0, 3422742171430479882] ++ tail) = some tail from by
      intro tail
      rfl) suffix2434
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix2434 = some suffix2436 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([0, 3398009906846984234] ++ tail) = some tail from by
      intro tail
      rfl) suffix2436
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix2436 = some suffix2436 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2436
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix2436 = some suffix2436 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2436
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix2436 = some suffix2440 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 3897584010202981834, 0, 3573228079719729170] ++ tail) = some tail from by
      intro tail
      rfl) suffix2440
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix2440 = some suffix2572 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 3744162554791950210, 0, 4122051507228366378, 4500217536418821234, 3762238525893756898, 3807582385884885974, 4077833547932987838, 3546567121325483522, 3717747887614031042, 4608730985430516126, 0, 4050090669802764050, 4391656156078675842, 4607749944969574010, 4607222127655753994, 4607310431948478554, 21, 3986961110173726882, 21, 4274659322370734498, 4598724981184821586, 3843417668412839362, 3969527254013678818, 3996232192294827690, 4140329788067362306, 3996258580951356730, 4266448170256044974, 4211916791321540274, 4509057609554023826, 3654442405831276234, 3798311303134852954, 3915396097236162282, 3717352063251896002, 3906503247517742538, 3906098627087742898, 4122227428577220354, 0, 4608686617643610486, 4608172260430099562, 4167703229728543842, 4419385838937019906, 0, 0, 3726174544192301410, 3959957104259971586, 21, 13, 3528411985033996250, 3663537565948999482, 3699249703510161514, 3861352901657196538, 13, 3672448007861729466, 0, 4077499295282394978, 3609424002011903602, 3879754329630843598, 3663916872638275590, 0, 3726667125930292386, 3834489634028795290, 3951609612560913610, 3780683933431386974, 3996935880424509806, 3933375311943947506, 4149574482295059326, 13, 13, 3771588772675982818, 3573632699588465978, 3708811057153897470, 3708415232774936122, 3861564008317637954, 1, 3780710321693635454, 3960951063853814198, 13, 3690743881918485754, 3501874172914586590, 3619090908595761734, 3600654297369490690, 3726834251781575630, 0, 3988025798911545350, 4464852844448403806, 4401926075903143942, 3916073397044761134, 4077771974728217582, 4411082327535153614, 4015117653775953926, 3907083790009618958, 4042323900606418950, 13, 3407087474456381250, 0, 13, 13, 13, 3519739037481952698, 3546461567957604146, 3663581546464532098, 13, 3510582304352208762, 13, 3555767834542912834, 13, 0, 3663942186454602890, 3825746317321450906, 3645734273521112794, 3690963784277603338, 3889254109269029438, 3528878178023011722, 0, 3492693108635402246, 0, 0, 3501179281397802994, 3627051372436703258, 3554897021719070954, 3725963438890567666, 3707575206318754082, 3896594449264732266, 13, 3361726022648367538, 13, 3465071319457483178, 13, 3564379210131432946, 3600073755473110754, 3289747593372469426] ++ tail) = some tail from by
      intro tail
      rfl) suffix2572
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix2572 = some suffix2717 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([0, 0, 17, 4607266021776915170, 4607336725218171530, 4499522644525004858, 4607626842264745882, 3978165016958752770, 4113246617308018618, 4148822415695689922, 4409925640690317410, 4472474658062268938, 4607547651137657314, 0, 4607715137967544034, 4608022597370550226, 4607618354566330762, 0, 4256697700041890538, 13, 3897047447040710954, 4104142660904106234, 4157803226302282274, 4436885665308490298, 13, 3879305727146441074, 4608493179240913394, 3708327271702050642, 0, 3969316147680343682, 4104432932485576170, 4113061899924936290, 4356221095296857434, 4364713722925250522, 4607837785330472762, 3807371278989637402, 3906450470682859178, 4095320179795801986, 3870192975413032770, 4050319368179373714, 4076927549428971610, 4302041559848376314, 3897425679762117898, 4086629640628040630, 4050143446553777770, 4266307432440518002, 13, 3789620763396634066, 3816404866556950290, 3924500053597927074, 3708450417163793946, 3843593590298408234, 3843232950316709674, 4005362536767993466, 0, 4608413964051608582, 4608511116044079822, 4607943681784084106, 4041567255462934042, 4302494558840346010, 4608713005125809202, 4608189594322540386, 4608260340755420858, 4365914390134477246, 4411073883797204998, 4590549013224117246, 4608686943381672638, 3906749538013377802, 4059625634454246922, 4050811949640274910, 4348128689791930838, 4248548120360261002, 4608827294188770322, 0, 4607670676206082458, 4013965115609512010, 4239083524067039218, 4463723489781610322, 3474447954149885994, 0, 13, 3762493612222568258, 13, 3924394500146198506, 3681288081600813034, 3825403269534201714, 3852090615662950594, 4041197819304302722, 13, 3663467196936468514, 3690233707935979794, 3843329706744379642, 13, 13, 13, 3780516806858602274, 3555468767229155050, 3672597541845874234, 3672307270650312634, 3807415259337340738, 13, 13, 3528596702903686930, 13, 3654477589901359074, 0, 4023552856844334794, 4302767237396878810, 4302345024705329202, 4608519490328549290, 3825614375506671546, 4059467304150726866, 3762722310783759850, 3906635188451776186, 3825772705642476874, 4051023055637943286, 4005582438833518234, 4284814411555329442, 3654750268919256682, 3834964622615811442, 3816624768471562098, 4050838337088886474, 0, 4085851185447721418, 4346945614231894498, 4095153053432838674, 3816105799134255266, 4005221798868629610, 13, 3816325701191391450, 4419667312466893234, 0, 4320783615651262470, 3987148381473002874, 4609734072350634894, 3645621781914621970, 2722144506818022018, 0, 4184068361232365906, 3617833066789923322, 3573184098668070890, 3662737121995724794, 13, 3307577273794447650, 3361338994153474514] ++ tail) = some tail from by
      intro tail
      rfl) suffix2717
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_09
