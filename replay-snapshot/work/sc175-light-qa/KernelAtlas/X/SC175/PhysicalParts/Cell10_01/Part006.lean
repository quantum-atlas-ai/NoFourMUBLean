import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_01.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_3_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.r T4_3.r T5_4.l suffix7188 = some suffix7191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.l.v) T1_10.r T2_1.l T3_10.r T4_3.r T5_4.l ([0, 9, 2364183830630414650] ++ tail) = some tail from by
      intro tail
      rfl) suffix7191
  | decide +kernel

theorem ok_root_10_3_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_1.l T3_10.r T4_3.r T5_4.r suffix7191 = some suffix7272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.l.v).add T3_10.r.v).add T4_3.r.v).add T5_4.r.v) T1_10.r T2_1.l T3_10.r T4_3.r T5_4.r ([0, 9, 9, 2273998644219966850, 2021999547025994470, 9, 1229066173090362826, 3920274344809949558, 0, 1051, 1051, 1051, 1051, 1107002073771145082, 1051, 1372521023370426354, 0, 1175, 1868990899413431386, 9, 9, 9, 203, 203, 9, 203, 203, 203, 9, 1175, 1051, 1977076946956768546, 1905019447458559090, 1175, 1053117113377486754, 9, 203, 203, 1887004980288230634, 1814947472200078394, 1175, 203, 1247290909389747826, 1220181488218142218, 0, 1051, 1051, 9, 2085164102484226654, 1193125015181063594, 5, 5, 203, 203, 203, 1995092110029115958, 203, 203, 1373594622986515522, 1337521948648797134, 1051, 1051, 1051, 1051, 1051, 1051, 1274145621988603322, 5, 203, 203, 1051, 295, 203, 203, 1193072075636471194, 1051, 2463465800749004058, 2238286034380952174, 1183826866381781178, 1079892669678745450, 1499246455569774002] ++ tail) = some tail from by
      intro tail
      rfl) suffix7272
  | decide +kernel

theorem ok_root_10_3_4_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.l suffix7273 = some suffix7306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.l ([0, 4050762951777326938, 203, 4204184569127114362, 203, 4105043650105317226, 203, 4357738050399245834, 203, 5, 203, 5, 203, 4041966832834320202, 203, 4267586824521651714, 203, 5, 203, 4023697364983224210, 203, 1175, 203, 4086932451706804138, 203, 5, 931, 931, 931, 3861347653036021906, 203, 4032871629766793098, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7306
  | decide +kernel

theorem ok_root_10_3_4_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.r suffix7306 = some suffix7339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7339
  | decide +kernel

theorem ok_root_10_3_4_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.l suffix7339 = some suffix7340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.l ([4159649726267922362] ++ tail) = some tail from by
      intro tail
      rfl) suffix7340
  | decide +kernel

theorem ok_root_10_3_4_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.r suffix7340 = some suffix7373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 931, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7373
  | decide +kernel

theorem ok_root_10_3_4_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.l suffix7373 = some suffix7406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.l ([0, 1175, 203, 3953253629146355170, 203, 1175, 203, 1175, 203, 1481339452306538494, 203, 4142475422757926250, 203, 1233421115289559038, 203, 2553512513092322906, 203, 1175, 203, 1175, 203, 1175, 203, 1175, 203, 1840786915260145662, 203, 2255905128806621174, 203, 2371938416742596606, 203, 2841601937006561666, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7406
  | decide +kernel

theorem ok_root_10_3_4_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.r suffix7406 = some suffix7439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7439
  | decide +kernel

theorem ok_root_10_3_4_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.l suffix7439 = some suffix7469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.l ([0, 3728240567387301114, 203, 203, 2760475854531454370, 203, 9, 3854403092813378698, 203, 3701359707111572490, 3683398128109986662, 2742593448956863802, 203, 2787647131906073598, 4241360963074659866, 203, 3917321434532099362, 3917356687623734394, 1175, 203, 2976613426503189938, 2895619027724641562, 4475592373270771114, 203, 4070496761629349042, 4052526403714626566, 2940707740426528394, 203, 2994742234351428946, 2886743812814865570] ++ tail) = some tail from by
      intro tail
      rfl) suffix7469
  | decide +kernel

theorem ok_root_10_3_4_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.r suffix7469 = some suffix7502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7502
  | decide +kernel

theorem ok_root_10_3_4_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.l suffix7502 = some suffix7528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.l ([0, 5, 931, 931, 931, 5, 931, 5, 931, 931, 931, 5, 931, 5, 931, 931, 931, 931, 5, 931, 931, 931, 931, 931, 931, 931] ++ tail) = some tail from by
      intro tail
      rfl) suffix7528
  | decide +kernel

theorem ok_root_10_3_4_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.r suffix7528 = some suffix7561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 931, 931, 931, 931, 931, 203, 931, 203, 931, 203, 203, 203, 203, 203, 203, 203, 931, 931, 931, 931, 931, 203, 931, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7561
  | decide +kernel

theorem ok_root_10_3_4_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.l suffix7561 = some suffix7562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.l ([3934452050095511354] ++ tail) = some tail from by
      intro tail
      rfl) suffix7562
  | decide +kernel

theorem ok_root_10_3_4_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.r suffix7562 = some suffix7595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.r ([0, 203, 203, 931, 203, 203, 203, 203, 203, 931, 931, 931, 931, 931, 203, 931, 203, 931, 203, 931, 203, 203, 203, 203, 203, 931, 931, 931, 931, 931, 203, 931, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7595
  | decide +kernel

theorem ok_root_10_3_4_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.l suffix7595 = some suffix7628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.l ([0, 1242714746466082310, 891452087513128166, 4331653244553008362, 203, 761079883857485822, 364789943102791418, 2526517424000312834, 1130401621919767574, 5, 792377268537137990, 4169286086574478594, 931, 2211265553515292618, 337768406055210254, 2571553592206689690, 1004300923046689502, 1498812561464762158, 931, 1886654150914088438, 931, 2435041931932278782, 787353745641373694, 2913826897396771106, 1058343607138094914, 5, 931, 5, 931, 2587936110839602518, 1786515116536110862, 3066949645697038474, 931] ++ tail) = some tail from by
      intro tail
      rfl) suffix7628
  | decide +kernel

theorem ok_root_10_3_4_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.r suffix7628 = some suffix7661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 931, 203, 203, 203, 8896141836417934, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 931, 203, 203, 203, 931, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7661
  | decide +kernel

theorem ok_root_10_3_4_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.l suffix7661 = some suffix7691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.l ([0, 4025610444965852170, 931, 17, 3791563830032802526, 2742690291921298642, 2589567904674776130, 17, 17, 931, 931, 17, 17, 17, 4340304021970490794, 931, 4268708127949919290, 931, 2985884611644114458, 931, 3030903067254883546, 2868791055759819842, 4205020060084868522, 931, 17, 931, 3057942403384477106, 931, 17, 931] ++ tail) = some tail from by
      intro tail
      rfl) suffix7691
  | decide +kernel

theorem ok_root_10_3_4_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.r suffix7691 = some suffix7724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 931, 203, 203, 203, 931, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 931, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7724
  | decide +kernel

theorem ok_root_10_3_4_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.l suffix7724 = some suffix7756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.l ([0, 5, 3797927831221049602, 5, 3897279821897537610, 1175, 1175, 1175, 1175, 5, 931, 5, 931, 5, 931, 3852322861586847922, 931, 5, 5, 5, 979, 1175, 1175, 3725870134061963714, 979, 5, 5, 931, 5, 3617409797793520226, 5, 931] ++ tail) = some tail from by
      intro tail
      rfl) suffix7756
  | decide +kernel

theorem ok_root_10_3_4_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.r suffix7756 = some suffix7789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 931, 203, 203, 203, 203, 203, 203, 203, 979, 979, 979, 979, 979, 203, 979, 203, 931, 931, 931, 931, 931, 203, 931, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7789
  | decide +kernel

theorem ok_root_10_3_4_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.l suffix7789 = some suffix7822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.l ([0, 3987659771871238066, 4014646211058341770, 4123040568114681586, 4159043011239483058, 4059884448508811210, 1175, 4285504414443116194, 4321506891919267394, 5, 931, 5, 931, 4014822029722130362, 931, 4213376400297563810, 931, 5, 979, 5, 3978626210115622826, 3870363682617694426, 979, 4041887633587050466, 979, 5, 931, 5, 3960611768731965346, 5, 931, 4005823609372153810, 931] ++ tail) = some tail from by
      intro tail
      rfl) suffix7822
  | decide +kernel

theorem ok_root_10_3_4_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.r suffix7822 = some suffix7855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.l.r ([0, 203, 203, 4195054259038852706, 203, 203, 203, 203, 203, 931, 203, 931, 203, 203, 203, 203, 203, 979, 979, 979, 979, 979, 203, 979, 203, 931, 931, 931, 931, 931, 203, 931, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7855
  | decide +kernel

theorem ok_root_10_3_4_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.l suffix7855 = some suffix7886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.l ([0, 1175, 1175, 1175, 203, 1175, 1175, 1175, 1175, 2065425615238397950, 1175, 2453258331259916286, 931, 1175, 1175, 3164079559087906814, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 1175, 3441496403006725158, 1175, 3608661898381236994, 1175, 1175, 2874270363024736254, 1175] ++ tail) = some tail from by
      intro tail
      rfl) suffix7886
  | decide +kernel

theorem ok_root_10_3_4_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.r suffix7886 = some suffix7919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 1175, 203, 203, 203, 1175, 203, 203, 203, 1175, 203, 203, 203, 1175, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7919
  | decide +kernel

theorem ok_root_10_3_4_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.l suffix7919 = some suffix7951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.l ([0, 1175, 1175, 4430459413815572034, 4457481106069116322, 1175, 1175, 3165711671085541130, 1175, 4096300075771238418, 931, 4493435145063241234, 931, 3408879585374214626, 1175, 3237892504914888362, 3084875644930999810, 3888474554539973122, 979, 4213481592426862674, 4610837586502786990, 1175, 1175, 1175, 3825415372396304818, 931, 4123312825919608866, 3868109055847308902, 3573784074382221094, 1175, 3764611102068709866, 3566566938824976778] ++ tail) = some tail from by
      intro tail
      rfl) suffix7951
  | decide +kernel

theorem ok_root_10_3_4_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.r suffix7951 = some suffix7984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 979, 203, 203, 203, 979, 203, 203, 203, 931, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix7984
  | decide +kernel

theorem ok_root_10_3_4_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.l suffix7984 = some suffix7998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.l ([0, 931, 931, 5, 931, 931, 931, 931, 931, 931, 931, 5, 931, 931] ++ tail) = some tail from by
      intro tail
      rfl) suffix7998
  | decide +kernel

theorem ok_root_10_3_4_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.r suffix7998 = some suffix8030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.l.r ([0, 931, 931, 931, 203, 931, 203, 203, 203, 931, 931, 931, 931, 931, 931, 931, 203, 931, 931, 931, 931, 931, 931, 931, 203, 931, 931, 931, 931, 931, 931, 931] ++ tail) = some tail from by
      intro tail
      rfl) suffix8030
  | decide +kernel

theorem ok_root_10_3_4_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.l suffix8030 = some suffix8031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.l ([3735800785175320770] ++ tail) = some tail from by
      intro tail
      rfl) suffix8031
  | decide +kernel

theorem ok_root_10_3_4_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.r suffix8031 = some suffix8064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.l.r ([0, 931, 203, 931, 931, 203, 203, 931, 203, 931, 931, 931, 931, 931, 203, 931, 203, 931, 931, 931, 931, 931, 203, 931, 203, 931, 931, 931, 931, 931, 931, 931, 931] ++ tail) = some tail from by
      intro tail
      rfl) suffix8064
  | decide +kernel

theorem ok_root_10_3_4_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.l suffix8064 = some suffix8091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.l ([0, 5, 931, 2088730816438869782, 931, 2595073669147664382, 1223525237124579326, 3136952777943555670, 931, 5, 931, 5, 931, 787054413058547710, 3127857953009310862, 931, 3414430859237792738, 5, 931, 2378030014387585022, 3000309812010426318, 1745911530870329342, 931, 5, 931, 2495062212537032702, 931] ++ tail) = some tail from by
      intro tail
      rfl) suffix8091
  | decide +kernel

theorem ok_root_10_3_4_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.r suffix8091 = some suffix8124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 931, 203, 931, 203, 931, 203, 931, 203, 931, 203, 931, 203, 1175, 203, 931, 203, 931, 931, 931, 203, 931, 931, 931, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8124
  | decide +kernel

theorem ok_root_10_3_4_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.l suffix8124 = some suffix8157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.l ([0, 2517113564267814358, 931, 4349143983939655186, 931, 3620724956008479146, 931, 3337112571644102210, 931, 931, 931, 4222884830632744466, 931, 3737651773075101962, 931, 3467769952219514314, 931, 3780379384821586274, 931, 4033161660150585338, 931, 3461071273755417974, 931, 4070988084412602818, 931, 5, 931, 5, 931, 3397941997820976150, 931, 3971513378207176978, 931] ++ tail) = some tail from by
      intro tail
      rfl) suffix8157
  | decide +kernel

theorem ok_root_10_3_4_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.r suffix8157 = some suffix8190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.l.r.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.r T5_4.l.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 931, 203, 931, 203, 203, 203, 931, 203, 931, 203, 931, 203, 203, 203, 931, 203, 931, 203, 931, 203, 931, 203, 931, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8190
  | decide +kernel

theorem ok_root_10_3_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_1.r.v).add T3_10.l.v).add T4_3.l.v).add T5_4.l.v) T1_10.r T2_1.r T3_10.l T4_3.l T5_4.l suffix7272 = some suffix8190 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_1.r T3_10.l T4_3.l T5_4.l suffix7273 = some suffix8190
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7724)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7502)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7306)
            · exact ok_root_10_3_4_b24_b0
            · exact ok_root_10_3_4_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7340)
            · exact ok_root_10_3_4_b24_b2
            · exact ok_root_10_3_4_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7406)
            · exact ok_root_10_3_4_b24_b4
            · exact ok_root_10_3_4_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
            · exact ok_root_10_3_4_b24_b6
            · exact ok_root_10_3_4_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7595)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7528)
            · exact ok_root_10_3_4_b24_b8
            · exact ok_root_10_3_4_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7562)
            · exact ok_root_10_3_4_b24_b10
            · exact ok_root_10_3_4_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7628)
            · exact ok_root_10_3_4_b24_b12
            · exact ok_root_10_3_4_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7691)
            · exact ok_root_10_3_4_b24_b14
            · exact ok_root_10_3_4_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7984)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7855)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7756)
            · exact ok_root_10_3_4_b24_b16
            · exact ok_root_10_3_4_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7822)
            · exact ok_root_10_3_4_b24_b18
            · exact ok_root_10_3_4_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7886)
            · exact ok_root_10_3_4_b24_b20
            · exact ok_root_10_3_4_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
            · exact ok_root_10_3_4_b24_b22
            · exact ok_root_10_3_4_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8064)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7998)
            · exact ok_root_10_3_4_b24_b24
            · exact ok_root_10_3_4_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8031)
            · exact ok_root_10_3_4_b24_b26
            · exact ok_root_10_3_4_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8124)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8091)
            · exact ok_root_10_3_4_b24_b28
            · exact ok_root_10_3_4_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8157)
            · exact ok_root_10_3_4_b24_b30
            · exact ok_root_10_3_4_b24_b31

theorem ok_root_10_3_4_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.l suffix8191 = some suffix8224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8224
  | decide +kernel

theorem ok_root_10_3_4_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.r suffix8224 = some suffix8244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8244
  | decide +kernel

theorem ok_root_10_3_4_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.l suffix8244 = some suffix8277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8277
  | decide +kernel

theorem ok_root_10_3_4_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.r suffix8277 = some suffix8301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 4609860774243005054, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8301
  | decide +kernel

theorem ok_root_10_3_4_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.l suffix8301 = some suffix8334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8334
  | decide +kernel

theorem ok_root_10_3_4_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.r suffix8334 = some suffix8367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8367
  | decide +kernel

theorem ok_root_10_3_4_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.l suffix8367 = some suffix8400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8400
  | decide +kernel

theorem ok_root_10_3_4_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.r suffix8400 = some suffix8433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8433
  | decide +kernel

theorem ok_root_10_3_4_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.l suffix8433 = some suffix8462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 931, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8462
  | decide +kernel

theorem ok_root_10_3_4_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.r suffix8462 = some suffix8472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8472
  | decide +kernel

theorem ok_root_10_3_4_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.l suffix8472 = some suffix8501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 931, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8501
  | decide +kernel

theorem ok_root_10_3_4_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.r suffix8501 = some suffix8502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.r ([3898476803060871254] ++ tail) = some tail from by
      intro tail
      rfl) suffix8502
  | decide +kernel

theorem ok_root_10_3_4_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.l suffix8502 = some suffix8535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8535
  | decide +kernel

theorem ok_root_10_3_4_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.r suffix8535 = some suffix8559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8559
  | decide +kernel

theorem ok_root_10_3_4_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.l suffix8559 = some suffix8592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8592
  | decide +kernel

theorem ok_root_10_3_4_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.r suffix8592 = some suffix8620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.l T2_1.r.r T3_10.l.r T4_3.l.r T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8620
  | decide +kernel

theorem ok_root_10_3_4_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.l suffix8620 = some suffix8653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 3743457982566898082, 1051, 203, 203, 203, 203, 203, 203, 3752544320872257914, 3770488367867763050, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8653
  | decide +kernel

theorem ok_root_10_3_4_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.r suffix8653 = some suffix8686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.l T5_4.r.r ([0, 203, 1051, 203, 1051, 203, 203, 203, 203, 203, 3986824040768608258, 203, 4113259236203435754, 203, 203, 203, 203, 1051, 1051, 295, 1051, 203, 1051, 203, 203, 3797430809435052378, 3824355667423009106, 3887788803611433082, 3923742859659843666, 203, 3688684694699776602, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8686
  | decide +kernel

theorem ok_root_10_3_4_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.l suffix8686 = some suffix8719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 295, 295, 203, 203, 203, 203, 203, 203, 931, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8719
  | decide +kernel

theorem ok_root_10_3_4_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.r suffix8719 = some suffix8752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.l T4_3.l.r T5_4.r.r ([0, 203, 295, 203, 295, 203, 203, 203, 203, 203, 203, 203, 295, 203, 203, 203, 203, 295, 295, 295, 295, 203, 203, 203, 203, 203, 295, 295, 295, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8752
  | decide +kernel

theorem ok_root_10_3_4_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.l suffix8752 = some suffix8785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8785
  | decide +kernel

theorem ok_root_10_3_4_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.r suffix8785 = some suffix8818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.l T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8818
  | decide +kernel

theorem ok_root_10_3_4_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.l suffix8818 = some suffix8851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8851
  | decide +kernel

theorem ok_root_10_3_4_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.r suffix8851 = some suffix8884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.l.v).add T3_10.l.r.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.l T3_10.l.r T4_3.l.r T5_4.r.r ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8884
  | decide +kernel

theorem ok_root_10_3_4_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.l suffix8884 = some suffix8917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 931, 931, 931, 931, 203, 203, 203, 203, 931, 3770567515516705082, 931, 931, 203, 203, 203, 203, 931, 931, 931, 931, 931, 931, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8917
  | decide +kernel

theorem ok_root_10_3_4_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.r suffix8917 = some suffix8940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.l.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.l T5_4.r.r ([0, 3941937535084664826, 203, 4113329596374455970, 203, 203, 203, 203, 931, 203, 203, 203, 3797518761766951202, 3887859155175741506, 3923817617868986394, 203, 3679800640738957834, 203, 203, 931, 3662094053794650562, 203, 3824487763462330418] ++ tail) = some tail from by
      intro tail
      rfl) suffix8940
  | decide +kernel

theorem ok_root_10_3_4_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.l suffix8940 = some suffix8973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 931, 203, 931, 931, 203, 203, 203, 203, 931, 203, 931, 295, 203, 203, 203, 203, 931, 931, 931, 931, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix8973
  | decide +kernel

theorem ok_root_10_3_4_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.r suffix8973 = some suffix9004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.l.v).add T4_3.l.r.v).add T5_4.r.r.v) T1_10.r.r T2_1.r.r T3_10.l.l T4_3.l.r T5_4.r.r ([0, 203, 4275811206758929738, 203, 295, 203, 203, 203, 203, 931, 931, 203, 203, 203, 203, 295, 295, 295, 295, 203, 203, 203, 203, 931, 4050305572715632306, 931, 295, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9004
  | decide +kernel

theorem ok_root_10_3_4_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.l suffix9004 = some suffix9037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_1.r.r.v).add T3_10.l.r.v).add T4_3.l.l.v).add T5_4.r.l.v) T1_10.r.r T2_1.r.r T3_10.l.r T4_3.l.l T5_4.r.l ([0, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203, 203] ++ tail) = some tail from by
      intro tail
      rfl) suffix9037
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_01
