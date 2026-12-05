import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell07_00
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_0.v).add v.v) T1_7 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([13, 1327111108951891966, 1390072975392558614, 1927548920335825658, 1947264542312504334, 1813000084896357734, 1317787593685913598, 1732240993805479350, 671652070483098170, 0, 0, 0, 0, 0, 0, 0, 0, 2498396188236060962, 1786516130525878770, 1254828380444957354] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix20 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1, 2163666290208370342, 13, 2198038090064776478, 1, 2775794637076933838, 2839845027647409430, 0, 0, 1, 313125741773979558, 2341879489187200270, 2524005369508797910, 2722672272439889374, 2497492290787052606, 0, 1173609947886596094, 97707831472652286, 0, 0, 0, 0, 0, 2346371024142923594, 1346572706200970174, 0, 1481172397263427850, 306243609550731098, 1678882686703245554, 1868895183878231938, 1310546016890172358, 2003397105225307978, 0, 5, 3146905885041759346, 3272676468974425674, 5, 1192651733487065298, 5, 2453869884522633346, 5, 1850757340270171618, 0, 2345217184537516090, 0, 5, 0, 0, 0, 5, 1425709701059845758, 448595587186204670, 1713878924934520358, 2074324693048892218] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_0.v).add T3_2.v).add v.v) T1_7 T2_0 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix74 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([2324956031338004478, 2109209670287904766] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix76 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([3463275543890562862, 3144416999894339030] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix78 = some suffix94 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([3744611156376108614, 0, 1, 2801861088374349822, 0, 2460660088669499390, 1532783393403195390, 2675558477389484030, 2522515837481725950, 1, 9, 2397086584192299006, 2289238425136393902, 3116638432535662590, 2981917994582191774, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix94
  | decide +kernel

noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_2.v).add T4_3.v).add v.v) T1_7 T2_0 T3_2 T4_3 v

theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix94 = some suffix95 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_0 ([3519580708249984238] ++ tail) = some tail from by
      intro tail
      rfl) suffix95
  | decide +kernel

theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix95 = some suffix101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_1 ([0, 2451840834884153342, 3000519990844923902, 3262470909893943022, 2703840851251224574, 3414797636846026750] ++ tail) = some tail from by
      intro tail
      rfl) suffix101
  | decide +kernel

theorem ok_root_2_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_2.l T4_3.l T5_2.l suffix102 = some suffix113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_2.l T4_3.l T5_2.l ([0, 1, 13, 1, 1, 13, 2321689503235842046, 1, 1, 1, 2843864840821776170] ++ tail) = some tail from by
      intro tail
      rfl) suffix113
  | decide +kernel

theorem ok_root_2_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_2.l T4_3.l T5_2.r suffix113 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_2.l T4_3.l T5_2.r ([0, 1, 8045343017455278, 8081290933951630, 880236634755239934, 709487279721008598, 0, 1, 1, 163, 163, 163, 163, 163, 163, 1, 1, 163, 163, 1, 1, 13, 8336026093833390, 1, 1, 163, 163, 1, 1, 1, 1, 7751995128774086, 1, 1, 7708023806619190, 8414035442892430, 1199763457736945662, 1353352286695422962, 2429520501659766782, 971337331086351002, 430843160191782910, 160918259786513878] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_2_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_2.l T4_3.r T5_2.l suffix155 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_2.l T4_3.r T5_2.l ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_2_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.l T3_2.l T4_3.r T5_2.r suffix157 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.l T3_2.l T4_3.r T5_2.r ([0, 13, 8634509133347602, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 13, 163, 163, 163, 163, 163, 163, 163, 163, 8555644520340338, 1462909024124299634, 495391833521977538, 8247254370340670, 8177868050476222, 8748631170329450, 2290586191741820030, 1035279267371415402, 13, 1517594333304239266, 13, 8669924699986842, 621492639958095978] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_2_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_2.r T4_3.l T5_2.l suffix194 = some suffix279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_2.r T4_3.l T5_2.l ([0, 1, 2987220626900221950, 2505454306463850326, 0, 1, 163, 163, 163, 1, 163, 163, 163, 1, 1, 163, 1, 1, 1, 163, 1, 1, 13, 163, 1, 1, 2568496248759786990, 163, 1, 1, 1, 1, 1, 167, 2909833706124353334, 2864393570104885246, 2892311408068795966, 0, 1, 2612728475655610102, 2631318348666772918, 163, 2918990627989364166, 2963701495054212678, 2865228632714911070, 163, 1, 1, 1, 163, 1, 2613233735931272670, 167, 2865026425541369374, 167, 167, 163, 3269620865813216790, 3090250215773445406, 167, 1, 1, 2514330182622387766, 167, 2882619126646316782, 2802257291099774390, 167, 1, 1, 1, 1, 2541386801499610830, 2289000856269430782, 1, 2522656087124991998, 2937535442641248254, 3838452294322634750, 3143519877991259862, 3297283238887693974, 4608053980731965026, 1, 3208696426508677118, 1, 2838390988467085142, 4059327322259890174] ++ tail) = some tail from by
      intro tail
      rfl) suffix279
  | decide +kernel

theorem ok_root_2_3_2_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.l.l T5_2.r.l suffix280 = some suffix281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.l.l T5_2.r.l ([1748433487470784510] ++ tail) = some tail from by
      intro tail
      rfl) suffix281
  | decide +kernel

theorem ok_root_2_3_2_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.l.l T5_2.r.r suffix281 = some suffix282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.l.l T5_2.r.r ([1424706824651238894] ++ tail) = some tail from by
      intro tail
      rfl) suffix282
  | decide +kernel

theorem ok_root_2_3_2_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.l.r T5_2.r.l suffix282 = some suffix315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.l.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 1, 1, 163, 163, 1, 163, 163, 163, 1, 825904082339246078, 163, 163, 167, 163, 163, 163, 1, 1, 163, 163, 1, 1, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix315
  | decide +kernel

theorem ok_root_2_3_2_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.l.r T5_2.r.r suffix315 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.l.r T5_2.r.r ([0, 163, 889649170534509546, 163, 163, 163, 1298931670915451898, 163, 163, 1, 1, 163, 163, 1, 9, 163, 163, 1042516531296947270, 1245407015378999882, 163, 163, 1622689664352226406, 1650229870827924034, 163, 163, 1, 9, 163, 484914203001486202, 1015099487303396886, 9, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_2_3_2_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.l.l T5_2.r.l suffix348 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.l.l T5_2.r.l ([2630110245548990430] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_2_3_2_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.l.l T5_2.r.r suffix349 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.l.l T5_2.r.r ([2234137099989356246] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_2_3_2_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.l.r T5_2.r.l suffix350 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.l.r T5_2.r.l ([0, 163, 163, 163, 163, 2954369282328411830, 2792240073004531262, 163, 163, 1, 1, 163, 163, 1, 2315043376292519934, 163, 163, 167, 167, 163, 163, 167, 167, 163, 163, 167, 167, 163, 163, 167, 167, 167, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_2_3_2_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.l.r T5_2.r.r suffix383 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.l.r T5_2.r.r ([0, 163, 1748632287452867662, 163, 163, 2567069376429059566, 2279384357349313646, 163, 163, 1280077795629371390, 9, 163, 163, 2009045234923999022, 9, 163, 163, 2288356372148145294, 9, 163, 163, 2873305311788043286, 9, 163, 163, 1631270631060426326, 9, 163, 163, 9, 9, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_2_3_2_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.l.l T5_2.r.l suffix416 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.l.l T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_2_3_2_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.l.l T5_2.r.r suffix417 = some suffix418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.l.l T5_2.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix418
  | decide +kernel

theorem ok_root_2_3_2_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.l.r T5_2.r.l suffix418 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.l.r T5_2.r.l ([0, 1, 1, 1, 1, 1, 1, 163, 1, 1, 1, 1, 1, 1, 167, 167, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_2_3_2_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.l.r T5_2.r.r suffix435 = some suffix436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.l.r T5_2.r.r ([97288070237761534] ++ tail) = some tail from by
      intro tail
      rfl) suffix436
  | decide +kernel

theorem ok_root_2_3_2_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.l.l T5_2.r.l suffix436 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.l.l T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_3_2_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.l.l T5_2.r.r suffix437 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.l.l T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

theorem ok_root_2_3_2_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.l.r T5_2.r.l suffix438 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.l.r T5_2.r.l ([0, 1, 1, 167, 163, 1, 1, 167, 167, 1, 1, 1, 1, 1, 1, 167, 167, 1, 1, 167, 167, 1, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_2_3_2_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.l.r T5_2.r.r suffix463 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.l.r T5_2.r.r ([1087024959724720126] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_2_3_2_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.l.l T5_2.r.l suffix464 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.l.l T5_2.r.l ([2198318576448909310] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_2_3_2_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.l.l T5_2.r.r suffix465 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.l.l T5_2.r.r ([1983117736375389114] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_2_3_2_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.l.r T5_2.r.l suffix466 = some suffix495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.l.r T5_2.r.l ([0, 3189780595667144702, 1316743604666584382, 3244126655344377802, 2969306115767459838, 3729786202319548414, 2279199630571154814, 167, 163, 1, 1, 2897824722058792958, 2618575384113827838, 1, 1361151204366733310, 167, 167, 1920269694681700834, 2668118902058753222, 3356483548973080298, 3215578119580322894, 2783848710074755506, 167, 167, 3239935316771856266, 3032712618905620478, 1946671683283274918, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix495
  | decide +kernel

theorem ok_root_2_3_2_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.l.r T5_2.r.r suffix495 = some suffix519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.l.r T5_2.r.r ([0, 1488355130422229522, 9, 2581922175720095618, 1416921659557386194, 2046098166141413882, 9, 163, 1857738157717952418, 9, 529958849339415434, 926205264983865778, 9, 9, 167, 9, 1777139089204483626, 1759168757059360290, 2379417151916529658, 2406878206439970266, 2182006019607721442, 1115338693938821378, 167, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix519
  | decide +kernel

theorem ok_root_2_3_2_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.l.l T5_2.r.l suffix519 = some suffix520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.l.l T5_2.r.l ([2999405260006141414] ++ tail) = some tail from by
      intro tail
      rfl) suffix520
  | decide +kernel

theorem ok_root_2_3_2_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.l.l T5_2.r.r suffix520 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.l.l T5_2.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_2_3_2_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.l.r T5_2.r.l suffix521 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.l.r T5_2.r.l ([0, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 3404729784266615138, 167, 167, 167, 167, 2828339726671703118, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_2_3_2_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.l.r T5_2.r.r suffix548 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.l.r T5_2.r.r ([0, 2648723352405707298, 9, 163, 167, 3179550051838364186, 167, 167, 9, 9, 167, 167, 167, 167, 167, 167, 2604781730979755458, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_2_3_2_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.l.l T5_2.r.l suffix571 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.l.l T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_2_3_2_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.l.l T5_2.r.r suffix572 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_2_3_2_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.l.r T5_2.r.l suffix572 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.l.r T5_2.r.l ([2794374429942394878] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_2_3_2_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.l.r T5_2.r.r suffix573 = some suffix574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.l.r T5_2.r.r ([1042850168651574510] ++ tail) = some tail from by
      intro tail
      rfl) suffix574
  | decide +kernel

theorem ok_root_2_3_2_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.l.l T5_2.r.l suffix574 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.l.l T5_2.r.l ([2405405106575454206] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_2_3_2_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.l.l T5_2.r.r suffix575 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_2_3_2_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.l.r T5_2.r.l suffix575 = some suffix594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.l.r T5_2.r.l ([0, 1, 1, 167, 167, 1, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix594
  | decide +kernel

theorem ok_root_2_3_2_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.l.r T5_2.r.r suffix594 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.r T4_3.l.r T5_2.r.r ([1875101791371799726] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_2_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_2.r T4_3.l T5_2.r suffix279 = some suffix595 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_2.r T4_3.l T5_2.r suffix280 = some suffix595
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix416)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix281)
            · exact ok_root_2_3_2_b5_b0
            · exact ok_root_2_3_2_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix315)
            · exact ok_root_2_3_2_b5_b2
            · exact ok_root_2_3_2_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix349)
            · exact ok_root_2_3_2_b5_b4
            · exact ok_root_2_3_2_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix383)
            · exact ok_root_2_3_2_b5_b6
            · exact ok_root_2_3_2_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix436)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix417)
            · exact ok_root_2_3_2_b5_b8
            · exact ok_root_2_3_2_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
            · exact ok_root_2_3_2_b5_b10
            · exact ok_root_2_3_2_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
            · exact ok_root_2_3_2_b5_b12
            · exact ok_root_2_3_2_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix463)
            · exact ok_root_2_3_2_b5_b14
            · exact ok_root_2_3_2_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix519)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix465)
            · exact ok_root_2_3_2_b5_b16
            · exact ok_root_2_3_2_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix495)
            · exact ok_root_2_3_2_b5_b18
            · exact ok_root_2_3_2_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
            · exact ok_root_2_3_2_b5_b20
            · exact ok_root_2_3_2_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix548)
            · exact ok_root_2_3_2_b5_b22
            · exact ok_root_2_3_2_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
            · exact ok_root_2_3_2_b5_b24
            · exact ok_root_2_3_2_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
            · exact ok_root_2_3_2_b5_b26
            · exact ok_root_2_3_2_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix575)
            · exact ok_root_2_3_2_b5_b28
            · exact ok_root_2_3_2_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
            · exact ok_root_2_3_2_b5_b30
            · exact ok_root_2_3_2_b5_b31

theorem ok_root_2_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_2.r T4_3.r T5_2.l suffix595 = some suffix672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_2.r T4_3.r T5_2.l ([0, 13, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 1, 163, 163, 163, 163, 163, 167, 163, 163, 163, 163, 13, 163, 163, 2443844920772909826, 2937799819319582062, 0, 163, 163, 163, 163, 2838466236386385142, 163, 2847719400012782734, 163, 2334564197733506526, 163, 2352850863044697446, 163, 2586458145471602046, 163, 2586704118424804638, 163, 167, 163, 167, 163, 167, 163, 167, 163, 167, 163, 167, 163, 167, 167, 167, 163, 3055402797433363630, 3037458527368002694, 1560806000947437566, 13, 2577819669335383582, 2298570250062405398, 2371312904839372310, 2920628346755935074, 13, 3482532433084030270, 4022475947725823286, 3537595107745327202, 13, 13, 2964891068669108054, 2956912230681926370] ++ tail) = some tail from by
      intro tail
      rfl) suffix672
  | decide +kernel

theorem ok_root_2_3_2_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.l suffix673 = some suffix706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix706
  | decide +kernel

theorem ok_root_2_3_2_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.r suffix706 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_2_3_2_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.l suffix739 = some suffix768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix768
  | decide +kernel

theorem ok_root_2_3_2_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.r suffix768 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_2_3_2_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.l suffix801 = some suffix834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix834
  | decide +kernel

theorem ok_root_2_3_2_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.r suffix834 = some suffix867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix867
  | decide +kernel

theorem ok_root_2_3_2_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.l suffix867 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_2_3_2_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.r suffix900 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_2_3_2_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.l suffix933 = some suffix958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 1, 1, 1, 163, 1, 163, 163, 163, 163, 163, 163, 163, 1, 167, 167, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix958
  | decide +kernel

theorem ok_root_2_3_2_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.r suffix958 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 1, 1, 163, 163, 163, 8020379430743062, 163, 163, 163, 163, 163, 163, 1, 9, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_2_3_2_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.l suffix983 = some suffix984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.l ([801029412728819086] ++ tail) = some tail from by
      intro tail
      rfl) suffix984
  | decide +kernel

theorem ok_root_2_3_2_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.r suffix984 = some suffix1009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1009
  | decide +kernel

theorem ok_root_2_3_2_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.l suffix1009 = some suffix1042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 1, 167, 167, 163, 167, 167, 167, 163, 163, 163, 163, 163, 167, 163, 163, 163, 167, 167, 167, 163, 167, 167, 167, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1042
  | decide +kernel

theorem ok_root_2_3_2_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.r suffix1042 = some suffix1075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 1, 163, 163, 167, 9, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 167, 167, 163, 163, 167, 167, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1075
  | decide +kernel

theorem ok_root_2_3_2_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.l suffix1075 = some suffix1108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 13, 163, 167, 163, 1426014792119754414, 163, 163, 163, 163, 163, 163, 163, 163, 163, 167, 163, 167, 163, 167, 163, 167, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1108
  | decide +kernel

theorem ok_root_2_3_2_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.r suffix1108 = some suffix1141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1141
  | decide +kernel

theorem ok_root_2_3_2_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.l suffix1141 = some suffix1172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 167, 163, 163, 163, 163, 163, 163, 163, 13, 3136352525607156918, 13, 167, 167, 167, 163, 13, 2875543969221275106, 167, 167, 167, 167, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1172
  | decide +kernel

theorem ok_root_2_3_2_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.r suffix1172 = some suffix1205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 629578588546136218, 163, 163, 163, 163, 163, 163, 2879585941272394878, 1795628038977746042, 2129434152364143118, 1931065280511865622, 167, 2209484550562640894, 163, 163, 1026053118804096658, 1133893674229298802, 1364270738944554018, 1318883628578501834, 167, 167, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1205
  | decide +kernel

theorem ok_root_2_3_2_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.l suffix1205 = some suffix1216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1216
  | decide +kernel

theorem ok_root_2_3_2_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.r suffix1216 = some suffix1247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 2102491745206923726, 13, 163, 163, 163, 163, 13, 1544353228739572558, 13, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1247
  | decide +kernel

theorem ok_root_2_3_2_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.l suffix1247 = some suffix1280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 167, 163, 163, 163, 167, 167, 167, 163, 167, 167, 167, 163, 167, 167, 167, 163, 167, 167, 167, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1280
  | decide +kernel

theorem ok_root_2_3_2_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.r suffix1280 = some suffix1313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 167, 163, 163, 167, 167, 163, 163, 167, 167, 163, 163, 167, 167, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1313
  | decide +kernel

theorem ok_root_2_3_2_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.l suffix1313 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 167, 163, 167, 163, 167, 163, 163, 167, 163, 167, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_2_3_2_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.r suffix1344 = some suffix1377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix1377
  | decide +kernel

theorem ok_root_2_3_2_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.l suffix1377 = some suffix1394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.l ([0, 13, 8248013875252686, 167, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix1394
  | decide +kernel

theorem ok_root_2_3_2_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.r suffix1394 = some suffix1417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.r ([0, 8231039238343686, 8249060225415914, 163, 8749742187747682, 163, 167, 163, 163, 167, 9, 167, 167, 8609150401239578, 13, 522133582496397050, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix1417
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_00
