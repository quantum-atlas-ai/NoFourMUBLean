import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell11_06
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_6.v).add v.v) T1_11 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1, 2281680148243451486, 3371014696996301810, 4114091954357148074, 4501787639787207146, 5, 3727592000057252074, 3398820748800825762, 1966071718725607430, 7392002381154354, 7797348659893858, 13, 7532829786892490, 7753015780948170, 1201283920822976510, 1052559373619204094] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix16 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([4330492524901767458, 0, 0, 4113907464959997154, 0, 3371834438840227818, 3782078913262393274, 0, 3415552232925921286, 3923789775388753926, 0, 3913634771331884546, 0, 0, 3217156414466408454, 3571362170063536486, 0, 2542513869149011974, 2704291796705435654, 2973918882565382150, 0, 0, 1264037546973839366, 1831016557206110214, 0, 0, 719190552995890158, 8004029051701202, 0, 13, 8056195929991450, 9006714223536106] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix48 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 3897584010202981834, 0, 3425427328838510834, 0, 4158204455825358854, 0, 4454065511242253434, 0, 0, 1, 3598383604979834894, 0, 1, 0, 2488699346051301382, 2687210151779729414, 0, 1795559110392520710, 395797793566970798, 0, 2344541331447701510, 1660548297828131858, 9, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix74 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3182666492573910690, 0, 3290752840681096850, 3200645388883847010, 9, 9, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix81 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3755041159020970910, 3584115290435150614, 3827433288137293830, 3836651112513007686, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix88 = some suffix90 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3583046704471728134, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix90
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix90 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 1355581917510737942, 1724876691323539654, 2390741405986643974, 2328357439661450618, 2958862379713978862, 0, 2319351334688960894, 2949625982320579334, 2706045881138561030, 3165439018543591430, 2859781585214826114, 3346171397321147094, 0, 0, 0, 2831715963297382406, 3530538718594867206, 1, 1, 4238756020805902342, 3683385949333218238, 3638025782332579846, 3728421946034414382, 0, 3584069263782274082, 1495191960588190930, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_6.v).add T3_7.v).add v.v) T1_11 T2_6 T3_7 v L5

noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_7.v).add T4_0.v).add v.v) T1_11 T2_6 T3_7 T4_0 v

theorem ok_root_7_0_0 : run_root_7_0 T5_0 suffix121 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_7_0_1 : run_root_7_0 T5_1 suffix121 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_7_0_2 : run_root_7_0 T5_2 suffix121 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_7_0_3 : run_root_7_0 T5_3 suffix121 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_7_0_4 : run_root_7_0 T5_4 suffix121 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_7_0_5 : run_root_7_0 T5_5 suffix121 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_7_0_6 : run_root_7_0 T5_6 suffix121 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_7_0_7 : run_root_7_0 T5_7 suffix121 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_7_0_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_11.l T2_6.l T3_7.l T4_0.l T5_8.l suffix123 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_11.l T2_6.l T3_7.l T4_0.l T5_8.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_7_0_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_11.l T2_6.l T3_7.l T4_0.l T5_8.r suffix124 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_11.l T2_6.l T3_7.l T4_0.l T5_8.r ([0, 954760871676531230, 1175437081421927038, 1544732912412430366, 1697855127755698310, 8661662370083986, 71852502374413474, 8881807405560290, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 17, 1346573369070810146, 1724876442257269230, 1868991449747493470, 8960007995127298, 216169223217411706, 0, 1091, 99, 875, 99, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 0, 99, 99, 99, 99, 99, 99, 99, 99, 1091, 1091, 99, 99, 875, 875, 99, 99, 1091, 99, 99, 99, 1091, 99, 99, 99, 1091, 1091, 1091, 99, 1091, 1091, 99, 99, 1256501814933262534, 260862889517118254, 1427638008109650630, 360187439983097106] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_7_0_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_11.l T2_6.l T3_7.l T4_0.r T5_8.l suffix221 = some suffix222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_11.l T2_6.l T3_7.l T4_0.r T5_8.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix222
  | decide +kernel

theorem ok_root_7_0_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_11.l T2_6.l T3_7.l T4_0.r T5_8.r suffix222 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_11.l T2_6.l T3_7.l T4_0.r T5_8.r ([0, 2156809363340746758, 2246951629950255110, 1, 0, 99, 99, 99, 99, 99, 99, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2390662769513783302, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2319352159946596382, 2418431188343013510, 2760344644542709766, 2850478132234862598, 0, 99, 99, 99, 99, 1091, 1091, 1091, 99, 99, 99, 1091, 1091, 1091, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1953984316065628190, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1868648814902136838, 764690154981523462, 0, 99, 1959063356752162990, 2436128816316940294, 918427981143704078, 0, 99, 99, 99, 99, 99, 99, 1091, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_7_0_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_11.l T2_6.l T3_7.r T4_0.l T5_8.l suffix395 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_11.l T2_6.l T3_7.r T4_0.l T5_8.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_7_0_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_11.l T2_6.l T3_7.r T4_0.l T5_8.r suffix396 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_11.l T2_6.l T3_7.r T4_0.l T5_8.r ([0, 21, 7328702894815506, 0, 875, 99, 0, 99, 99, 99, 99, 823, 99, 99, 99, 99, 99, 99, 875, 823, 99, 99, 99, 99, 99, 99, 21, 99, 99, 99, 21, 99, 99, 5503789665209630, 21, 7459961516186274, 0, 875, 875, 875, 875, 875, 875, 0, 875, 99, 99, 99, 875, 875, 99, 99, 875, 875, 99, 99, 875, 875, 875, 99, 1091, 99, 99, 99, 875, 875, 99, 1091, 1091, 1091, 99, 875, 875, 99, 21, 41294371087577014, 7258257118148674, 7371760428612114, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_7_0_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_11.l T2_6.l T3_7.r T4_0.r T5_8.l suffix475 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_11.l T2_6.l T3_7.r T4_0.r T5_8.l ([8989099453739606] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_7_0_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_11.l T2_6.l T3_7.r T4_0.r T5_8.r suffix476 = some suffix659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_11.l T2_6.l T3_7.r T4_0.r T5_8.r ([0, 0, 99, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 99, 99, 875, 99, 99, 875, 99, 99, 1828469080547261354, 0, 99, 99, 875, 875, 1091, 875, 1091, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 875, 99, 99, 99, 875, 875, 875, 99, 875, 99, 875, 875, 99, 99, 99, 99, 875, 0, 99, 99, 99, 99, 875, 99, 99, 99, 0, 99, 99, 99, 99, 99, 99, 385711877833936902, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 99, 99, 99, 99, 99, 99, 99, 99, 266544708315450990, 0, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix659
  | decide +kernel

theorem ok_root_7_0_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_11.l T2_6.r T3_7.l T4_0.l T5_8.l suffix659 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_11.l T2_6.r T3_7.l T4_0.l T5_8.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_7_0_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_11.l T2_6.r T3_7.l T4_0.l T5_8.r suffix660 = some suffix708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_11.l T2_6.r T3_7.l T4_0.l T5_8.r ([0, 17, 17, 2085163742276723746, 17, 630499727585728586, 0, 1091, 1091, 1091, 1091, 1091, 0, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 17, 17, 1932040054195636322, 17, 936454059873326962, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix708
  | decide +kernel

theorem ok_root_7_0_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_11.l T2_6.r T3_7.l T4_0.r T5_8.l suffix708 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_11.l T2_6.r T3_7.l T4_0.r T5_8.l ([1841969519758168958] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_7_0_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_11.l T2_6.r T3_7.l T4_0.r T5_8.r suffix709 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_11.l T2_6.r T3_7.l T4_0.r T5_8.r ([0, 17, 2661625104389407358, 3202057712466288870, 0, 1091, 1091, 1091, 1091, 1091, 1091, 0, 1091, 99, 1091, 99, 1091, 99, 99, 99, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 99, 1091, 99, 1091, 99, 99, 99, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 2287711903155229334, 0, 1091, 99, 99, 99, 99, 1091, 99, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 99, 99, 99, 99, 1091, 99, 1091, 1091, 1091, 1091, 99, 1091, 17, 3512805665889551086, 2940847637824284154, 0, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 1091, 5, 4062139087421707522, 2184242736883761854, 2697653772924403934, 1256501065790211134, 0, 1091, 99, 1091, 99, 1091, 99, 1091, 1091, 1091, 1091, 1091, 99, 0, 99, 99, 1091, 99, 99, 1091, 1091, 1091, 99, 1091, 2165954350280116066, 3111983663698986266] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_7_0_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_11.l T2_6.r T3_7.r T4_0.l T5_8.l suffix828 = some suffix829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_11.l T2_6.r T3_7.r T4_0.l T5_8.l ([8827909189184330] ++ tail) = some tail from by
      intro tail
      rfl) suffix829
  | decide +kernel

theorem ok_root_7_0_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_11.l T2_6.r T3_7.r T4_0.l T5_8.r suffix829 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_11.l T2_6.r T3_7.r T4_0.l T5_8.r ([0, 7723432149130122, 97742192863689814, 166630016129047034, 0, 875, 875, 875, 875, 875, 875, 875, 875, 1091, 875, 875, 875, 875, 875, 875, 1091, 1091, 1091, 1091, 875, 875, 875, 1091, 1091, 1091, 875, 771140916636282878, 1255369607504202966, 842169271810932394, 1370405162008104958, 547847069137804138, 1299904226258553722] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_7_0_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_11.l T2_6.r T3_7.r T4_0.r T5_8.l suffix866 = some suffix867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_11.l T2_6.r T3_7.r T4_0.r T5_8.l ([2075418085698836618] ++ tail) = some tail from by
      intro tail
      rfl) suffix867
  | decide +kernel

theorem ok_root_7_0_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_11.l T2_6.r T3_7.r T4_0.r T5_8.r suffix867 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_11.l T2_6.r T3_7.r T4_0.r T5_8.r ([0, 0, 1091, 1091, 1091, 0, 875, 99, 99, 99, 875, 99, 875, 99, 1091, 875, 1091, 1091, 875, 875, 875, 875, 1091, 99, 99, 99, 875, 99, 1091, 99, 1091, 1091, 1091, 99, 1091, 875, 1091, 1091, 1732815026697348414, 0, 99, 99, 1091, 99, 1091, 99, 99, 1091, 99, 1091, 1091, 1091, 1091, 99, 99, 99, 99, 99, 99, 99, 1091, 99, 99, 1091, 99, 99, 0, 875, 875, 875, 99, 875, 875, 875, 875, 875, 99, 875, 875, 0, 99, 99, 875, 99, 99, 1091, 1091, 2804406599936908194, 2957325689574923854, 2354438724948859046, 2441791969622974462, 5, 602369652276300370, 0, 1091, 99, 1091, 99, 99, 99, 1091, 1091, 1091, 1091, 1091, 99, 1091, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1091, 915229527588786054, 0, 99, 1091, 999795126887418326, 3020437614110538618, 1577552903690465198, 2576969975185514462] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_7_0_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_11.r T2_6.l T3_7.l T4_0.l T5_8.l suffix996 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_11.r T2_6.l T3_7.l T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_7_0_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_11.r T2_6.l T3_7.l T4_0.l T5_8.r suffix996 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_11.r T2_6.l T3_7.l T4_0.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_7_0_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_11.r T2_6.l T3_7.l T4_0.r T5_8.l suffix996 = some suffix996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_11.r T2_6.l T3_7.l T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix996
  | decide +kernel

theorem ok_root_7_0_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_11.r T2_6.l T3_7.l T4_0.r T5_8.r suffix996 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_11.r T2_6.l T3_7.l T4_0.r T5_8.r ([1035099028278886442] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_7_0_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_11.r T2_6.l T3_7.r T4_0.l T5_8.l suffix997 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_11.r T2_6.l T3_7.r T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_7_0_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_11.r T2_6.l T3_7.r T4_0.l T5_8.r suffix997 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_11.r T2_6.l T3_7.r T4_0.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_7_0_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_11.r T2_6.l T3_7.r T4_0.r T5_8.l suffix997 = some suffix997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_11.r T2_6.l T3_7.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix997
  | decide +kernel

theorem ok_root_7_0_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_11.r T2_6.l T3_7.r T4_0.r T5_8.r suffix997 = some suffix998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_11.r T2_6.l T3_7.r T4_0.r T5_8.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix998
  | decide +kernel

theorem ok_root_7_0_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_11.r T2_6.r T3_7.l T4_0.l T5_8.l suffix998 = some suffix998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_11.r T2_6.r T3_7.l T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix998
  | decide +kernel

theorem ok_root_7_0_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_11.r T2_6.r T3_7.l T4_0.l T5_8.r suffix998 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_11.r T2_6.r T3_7.l T4_0.l T5_8.r ([1840903529341462754] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_7_0_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_11.r T2_6.r T3_7.l T4_0.r T5_8.l suffix999 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_11.r T2_6.r T3_7.l T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_7_0_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_11.r T2_6.r T3_7.l T4_0.r T5_8.r suffix999 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_11.r T2_6.r T3_7.l T4_0.r T5_8.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_7_0_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_11.r T2_6.r T3_7.r T4_0.l T5_8.l suffix1000 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_11.r T2_6.r T3_7.r T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_7_0_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_11.r T2_6.r T3_7.r T4_0.l T5_8.r suffix1000 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_11.r T2_6.r T3_7.r T4_0.l T5_8.r ([1007442929652386586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_7_0_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_11.r T2_6.r T3_7.r T4_0.r T5_8.l suffix1001 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_11.r T2_6.r T3_7.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_7_0_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_11.r T2_6.r T3_7.r T4_0.r T5_8.r suffix1001 = some suffix1003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_6.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_11.r T2_6.r T3_7.r T4_0.r T5_8.r ([0, 1210069728713631874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1003
  | decide +kernel

theorem ok_root_7_0_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_7.v).add T4_0.v).add T5_8.v) T1_11 T2_6 T3_7 T4_0 T5_8 suffix122 = some suffix1003 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_6 T3_7 T4_0 T5_8 suffix123 = some suffix1003
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix395)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix124)
            · exact ok_root_7_0_8_b0
            · exact ok_root_7_0_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix222)
            · exact ok_root_7_0_8_b2
            · exact ok_root_7_0_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix396)
            · exact ok_root_7_0_8_b4
            · exact ok_root_7_0_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
            · exact ok_root_7_0_8_b6
            · exact ok_root_7_0_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
            · exact ok_root_7_0_8_b8
            · exact ok_root_7_0_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix709)
            · exact ok_root_7_0_8_b10
            · exact ok_root_7_0_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix829)
            · exact ok_root_7_0_8_b12
            · exact ok_root_7_0_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix867)
            · exact ok_root_7_0_8_b14
            · exact ok_root_7_0_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
            · exact ok_root_7_0_8_b16
            · exact ok_root_7_0_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix996)
            · exact ok_root_7_0_8_b18
            · exact ok_root_7_0_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
            · exact ok_root_7_0_8_b20
            · exact ok_root_7_0_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix997)
            · exact ok_root_7_0_8_b22
            · exact ok_root_7_0_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix998)
            · exact ok_root_7_0_8_b24
            · exact ok_root_7_0_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix999)
            · exact ok_root_7_0_8_b26
            · exact ok_root_7_0_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1000)
            · exact ok_root_7_0_8_b28
            · exact ok_root_7_0_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
            · exact ok_root_7_0_8_b30
            · exact ok_root_7_0_8_b31

theorem ok_root_7_0_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.l T4_0.l T5_9.l suffix1004 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.l T4_0.l T5_9.l ([0, 1445652887030633182, 1715868684041016142, 1914027737835999470, 2139207538581098854, 522089061901399354, 972308033545696738, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 1652818409718157982, 1724875960739295942, 99, 1235, 823, 639, 99, 639, 1259, 1751897421056144214, 75, 75, 99, 639, 99, 75, 1310544460332856070, 1391609202018800430, 99, 1235, 823, 945145578394744210, 99, 1235, 1328558695641953182, 1418630645164176326, 99, 1742890153232986838, 864124636776887786, 972210959047194122, 99, 99, 1607781966843237514, 1877997755263685890, 2076156843401581270, 2301336626950042454, 639436909965211402, 1125684657120081842, 0, 99, 99, 99, 75, 99, 99, 99, 99, 1091, 1259, 99, 75, 99, 1259, 99, 75, 99, 99, 99, 99, 99, 99, 99, 99, 1175436029318837370, 1274515186677339290, 99, 99, 1091, 810125061036963554, 99, 99, 0, 1259, 1259, 75, 75, 1259, 1259, 75, 75, 1259, 75, 75, 75, 1259, 1259, 75, 75, 1346572926656074794, 1436644876178306130, 75, 75, 891181212763158130, 999267535025075858, 99, 75, 1373594352638366906, 1463666302160590050, 75, 75, 1259, 1259, 75, 75, 1472674399277297966, 1724875763456233886, 341592799914751586, 728814157679294170, 639006670701196262, 1026157655426593938, 1643810583872140086, 1887004735911433134, 485847943853635586, 963062241005811826, 765335235318511058, 1184011395935499922] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_7_0_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.l T4_0.l T5_9.r suffix1161 = some suffix1240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.l T4_0.l T5_9.r ([0, 1959062831764370390, 2355380105711743462, 1372934602720540346, 0, 1787926303915774718, 5, 639, 639, 639, 639, 639, 639, 1814947764232622982, 1859983683146609606, 75, 639, 639, 639, 639, 639, 5, 1235, 5, 5, 5, 1235, 1235, 1490688183308809206, 1805940487819531014, 1859983605988258622, 1062256485955794498, 1143268408184272530, 1274145759511442674, 639, 0, 2193250441976279678, 639, 639, 639, 639, 5, 1436072804054201826, 2517509176900809702, 1571329664733902978, 0, 1850976415222666258, 1896012334136644690, 75, 75, 639, 639, 75, 75, 1259, 75, 75, 1259, 1259, 75, 75, 1517709609282712706, 75, 1887005040543683550, 1098329057281439434, 1174846175967180562, 75, 1409262192187930090, 75, 75, 1259, 75, 75, 3969619610931534398, 1968069885434974742, 1399753830781941098, 1741750007695931002, 1652069003243116402, 2011983139495860314] ++ tail) = some tail from by
      intro tail
      rfl) suffix1240
  | decide +kernel

theorem ok_root_7_0_9_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.l suffix1241 = some suffix1242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.l ([2391145879553540102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1242
  | decide +kernel

theorem ok_root_7_0_9_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.r suffix1242 = some suffix1243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.r ([2580384895699238918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1243
  | decide +kernel

theorem ok_root_7_0_9_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.l suffix1243 = some suffix1244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.l ([2715062297375940614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1244
  | decide +kernel

theorem ok_root_7_0_9_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.r suffix1244 = some suffix1245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.r ([2859221396983619590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1245
  | decide +kernel

theorem ok_root_7_0_9_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.l suffix1245 = some suffix1278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 75, 99, 99, 99, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix1278
  | decide +kernel

theorem ok_root_7_0_9_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.r suffix1278 = some suffix1311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.r ([0, 99, 99, 99, 75, 99, 99, 99, 99, 75, 75, 75, 75, 75, 75, 75, 75, 99, 99, 99, 99, 99, 99, 99, 99, 75, 75, 75, 75, 99, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix1311
  | decide +kernel

theorem ok_root_7_0_9_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.l suffix1311 = some suffix1341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix1341
  | decide +kernel

theorem ok_root_7_0_9_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.r suffix1341 = some suffix1374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.r ([0, 99, 99, 99, 99, 99, 99, 99, 99, 75, 75, 75, 75, 75, 75, 75, 75, 99, 99, 99, 99, 99, 99, 99, 99, 75, 75, 99, 75, 75, 75, 99, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix1374
  | decide +kernel

theorem ok_root_7_0_9_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.l suffix1374 = some suffix1375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.l ([2580560594304983286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1375
  | decide +kernel

theorem ok_root_7_0_9_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.r suffix1375 = some suffix1376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.r ([2769711580834513270] ++ tail) = some tail from by
      intro tail
      rfl) suffix1376
  | decide +kernel

theorem ok_root_7_0_9_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.l suffix1376 = some suffix1377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.l ([2994672398988656646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1377
  | decide +kernel

theorem ok_root_7_0_9_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.r suffix1377 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.r ([3192927427636813830] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_7_0_9_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.l T5_9.l.l suffix1378 = some suffix1411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.l T5_9.l.l ([0, 99, 75, 99, 75, 99, 75, 99, 75, 99, 75, 75, 75, 99, 75, 99, 75, 99, 75, 99, 75, 99, 99, 99, 75, 99, 75, 99, 75, 99, 75, 99, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix1411
  | decide +kernel

theorem ok_root_7_0_9_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.l T5_9.l.r suffix1411 = some suffix1444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.l T5_9.l.r ([0, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix1444
  | decide +kernel

theorem ok_root_7_0_9_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.r T5_9.l.l suffix1444 = some suffix1477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.r T5_9.l.l ([0, 99, 75, 99, 75, 99, 75, 99, 75, 99, 75, 99, 75, 99, 75, 99, 75, 99, 75, 99, 99, 99, 75, 99, 99, 99, 75, 99, 75, 99, 75, 99, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix1477
  | decide +kernel

theorem ok_root_7_0_9_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.r T5_9.l.r suffix1477 = some suffix1510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.l.r T3_7.l.r T4_0.r.r T5_9.l.r ([0, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix1510
  | decide +kernel

theorem ok_root_7_0_9_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.l suffix1510 = some suffix1511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.l ([1994837410578731014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1511
  | decide +kernel

theorem ok_root_7_0_9_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.r suffix1511 = some suffix1512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.l T5_9.l.r ([2166061976738263046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1512
  | decide +kernel

theorem ok_root_7_0_9_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.l suffix1512 = some suffix1513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1513
  | decide +kernel

theorem ok_root_7_0_9_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.r suffix1513 = some suffix1514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.l.l T4_0.r.r T5_9.l.r ([2507913782843310086] ++ tail) = some tail from by
      intro tail
      rfl) suffix1514
  | decide +kernel

theorem ok_root_7_0_9_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.l suffix1514 = some suffix1542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix1542
  | decide +kernel

theorem ok_root_7_0_9_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.r suffix1542 = some suffix1575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.l T5_9.l.r ([0, 99, 1235, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1337504399844438542, 1409561933694104118, 99, 1706861399461654798, 99, 1008090403158619322, 99, 99, 99, 1427611340473627334, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix1575
  | decide +kernel

theorem ok_root_7_0_9_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.l suffix1575 = some suffix1591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix1591
  | decide +kernel

theorem ok_root_7_0_9_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.r suffix1591 = some suffix1620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.l.r.v).add T4_0.r.r.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.l T3_7.l.r T4_0.r.r T5_9.l.r ([0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix1620
  | decide +kernel

theorem ok_root_7_0_9_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.l suffix1620 = some suffix1621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.l ([2112185546321441054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1621
  | decide +kernel

theorem ok_root_7_0_9_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.r suffix1621 = some suffix1622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.l.v).add T5_9.l.r.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.l T5_9.l.r ([2319350905636770206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1622
  | decide +kernel

theorem ok_root_7_0_9_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.l suffix1622 = some suffix1623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.l.l.v).add T4_0.r.r.v).add T5_9.l.l.v) T1_11.l.r T2_6.l.r T3_7.l.l T4_0.r.r T5_9.l.l ([2553301425235705862] ++ tail) = some tail from by
      intro tail
      rfl) suffix1623
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_06
