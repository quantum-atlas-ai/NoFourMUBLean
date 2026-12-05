import MUB6Joint.FirstArithmetic.Parts.Slab11_05.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_11.v).add T2_5.v).add v.v) T1_11 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix21 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2062655821596625746, 0, 0, 13, 0, 13, 0, 0, 1947415421287760962, 0, 13, 4609768511506523258, 4601227470771995334, 4608932908330362626, 4555153535463016082, 0, 0, 0, 4608459014506874218, 4608459066121962754, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix21
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix21 = some suffix38 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 13, 0, 0, 4607619288136967930, 4607496323273524970, 4607532065865557282, 17, 17, 17, 0, 4607409736665948582, 4041598032244621478, 0, 3316446975724303490, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix38
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix38 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([17, 0, 3949664331450901682, 4210873698257371486, 17, 3172173380664276794, 9, 0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix47 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([9, 0, 2945361141313239410, 0, 4066757662400051394] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix52 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([1369092891269973154, 2220272173134260270, 0, 0, 0, 413570309438086814, 0, 0, 0, 0, 2215776093073140594, 0, 1945560458902391778, 1891577822748884038, 1441156862643035350, 17, 17, 2071660879319551094, 2153402327295216642, 1765415571781107190, 2540035751021537882, 2476985888206195354, 0, 1459171724073680518, 17, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_11.v).add T2_5.v).add T3_5.v).add v.v) T1_11 T2_5 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix79 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix79 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_1 ([17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix81 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([1089567651495144370, 8380238612868026, 450356619422885086] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix84 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([1939485742155713418, 7706209162022070] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix86 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([13, 0, 1884167113898601458, 0, 978996365280406718, 6359952691142038, 1163415251927453062, 1569231799088393230, 691029871927528870, 6861201026592278, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

noncomputable def run_root_5_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_5.v).add T3_5.v).add T4_5.v).add v.v) T1_11 T2_5 T3_5 T4_5 v

theorem ok_root_5_5_0 : run_root_5_5 T5_0 suffix97 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_0 ([3433370201442150426] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_5_5_1 : run_root_5_5 T5_1 suffix98 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_1 ([0, 1963600627584871462, 9, 2153657414076680970, 2279459360120064954, 2675143809115154930, 9, 2873697892594117002, 13, 2819697981746792794, 2388728601863449178, 3027549685630945226] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_5_5_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_5.l T3_5.l T4_5.l T5_2.l suffix111 = some suffix112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_5.l T3_5.l T4_5.l T5_2.l ([1369099483621469438] ++ tail) = some tail from by
      intro tail
      rfl) suffix112
  | decide +kernel

theorem ok_root_5_5_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_5.l T3_5.l T4_5.l T5_2.r suffix112 = some suffix113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_5.l T3_5.l T4_5.l T5_2.r ([572041965393964574] ++ tail) = some tail from by
      intro tail
      rfl) suffix113
  | decide +kernel

theorem ok_root_5_5_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_5.l T3_5.l T4_5.r T5_2.l suffix113 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_5.l T3_5.l T4_5.r T5_2.l ([2287834798995638794] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

theorem ok_root_5_5_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_5.l T3_5.l T4_5.r T5_2.r suffix114 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_5.l T3_5.l T4_5.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

theorem ok_root_5_5_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_5.l T3_5.r T4_5.l T5_2.l suffix114 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_5.l T3_5.r T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

theorem ok_root_5_5_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_5.l T3_5.r T4_5.l T5_2.r suffix114 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_5.l T3_5.r T4_5.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

theorem ok_root_5_5_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_5.l T3_5.r T4_5.r T5_2.l suffix114 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_5.l T3_5.r T4_5.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

theorem ok_root_5_5_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_5.l T3_5.r T4_5.r T5_2.r suffix114 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_5.l T3_5.r T4_5.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

theorem ok_root_5_5_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_5.r T3_5.l T4_5.l T5_2.l suffix114 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_5.r T3_5.l T4_5.l T5_2.l ([1351550522136788038] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_5_5_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_5.r T3_5.l T4_5.l T5_2.r suffix115 = some suffix116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_5.r T3_5.l T4_5.l T5_2.r ([347221949530217806] ++ tail) = some tail from by
      intro tail
      rfl) suffix116
  | decide +kernel

theorem ok_root_5_5_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_5.r T3_5.l T4_5.r T5_2.l suffix116 = some suffix117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_5.r T3_5.l T4_5.r T5_2.l ([2242798382025333018] ++ tail) = some tail from by
      intro tail
      rfl) suffix117
  | decide +kernel

theorem ok_root_5_5_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_5.r T3_5.l T4_5.r T5_2.r suffix117 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_5.r T3_5.l T4_5.r T5_2.r ([1828467628447979922] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_5_5_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_5.r T3_5.r T4_5.l T5_2.l suffix118 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.l T2_5.r T3_5.r T4_5.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_5_5_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_5.r T3_5.r T4_5.l T5_2.r suffix118 = some suffix119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.l T2_5.r T3_5.r T4_5.l T5_2.r ([6185134394022690] ++ tail) = some tail from by
      intro tail
      rfl) suffix119
  | decide +kernel

theorem ok_root_5_5_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_5.r T3_5.r T4_5.r T5_2.l suffix119 = some suffix119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.l T2_5.r T3_5.r T4_5.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix119
  | decide +kernel

theorem ok_root_5_5_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_5.r T3_5.r T4_5.r T5_2.r suffix119 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.l T2_5.r T3_5.r T4_5.r T5_2.r ([382926918900193154] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_5_5_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_5.l T3_5.l T4_5.l T5_2.l suffix120 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_5.l T3_5.l T4_5.l T5_2.l ([1828950215988874462] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_5_5_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_5.l T3_5.l T4_5.l T5_2.r suffix121 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_5.l T3_5.l T4_5.l T5_2.r ([1130734356388884070] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_5_5_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_5.l T3_5.l T4_5.r T5_2.l suffix122 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_5.l T3_5.l T4_5.r T5_2.l ([2485992899551005394] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_5_5_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_5.l T3_5.l T4_5.r T5_2.r suffix123 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_5.l T3_5.l T4_5.r T5_2.r ([2179748451131050946] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_5_5_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_5.l T3_5.r T4_5.l T5_2.l suffix124 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_5.l T3_5.r T4_5.l T5_2.l ([1559389693305162982] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_5_5_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_5.l T3_5.r T4_5.l T5_2.r suffix125 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_5.l T3_5.r T4_5.l T5_2.r ([465068280103308966] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_5_5_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_5.l T3_5.r T4_5.r T5_2.l suffix126 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_5.l T3_5.r T4_5.r T5_2.l ([2549553468064156378] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_5_5_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_5.l T3_5.r T4_5.r T5_2.r suffix127 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.l.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_5.l T3_5.r T4_5.r T5_2.r ([1855937999474314414] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_5_5_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_5.r T3_5.l T4_5.l T5_2.l suffix128 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_5.r T3_5.l T4_5.l T5_2.l ([0, 1441385088891727334, 672839551901379998, 9, 1095373521274129574, 1730450990180850586, 1289533633604999922, 1901209544196427350, 13, 13, 1496373761281314310, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_5_5_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_5.r T3_5.l T4_5.l T5_2.r suffix140 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.l.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_5.r T3_5.l T4_5.l T5_2.r ([0, 923242794094358382, 509817978152832502, 5424066767343318, 1162619205266709830, 220803976319156222, 384925834780097822, 420092615211719878, 5832547996237134, 1522652397978505214, 591897903784800110, 933252593342263278, 609082076441882622, 1757538558214675894, 1234738482941009918, 13, 303984186537823974, 1262643976925310286, 357174195704991742] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_5_5_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_5.r T3_5.l T4_5.r T5_2.l suffix159 = some suffix175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_5.r T3_5.l T4_5.r T5_2.l ([0, 17, 9, 9, 17, 2278826427450636770, 1855945408295327866, 2594079548189619610, 17, 2450323707594738370, 2170942570390211654, 17, 2657154574392302562, 13, 2297526311682230930, 2981388695177619290] ++ tail) = some tail from by
      intro tail
      rfl) suffix175
  | decide +kernel

theorem ok_root_5_5_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_5.r T3_5.l T4_5.r T5_2.r suffix175 = some suffix282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.l.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_5.r T3_5.l T4_5.r T5_2.r ([0, 17, 1351085931178134498, 896222746594602254, 17, 1999603769925819034, 1711373865914252114, 1279203576152226266, 607991837926816610, 2305849549751604914, 17, 17, 17, 1774423918201622038, 1342078860469735222, 17, 17, 2413934484382735526, 2152726328312438086, 17, 0, 1333712010842361494, 1094872332505665534, 17, 17, 9, 537336778510675190, 9, 1324486992605326042, 1749138289223801402, 1352496066699222070, 2477362879402080266, 2197761960080742946, 1042592117957195922, 402869864965175922, 1577474340301763914, 1207884999956920170, 2135687072330493950, 1982583007137050622, 17, 17, 1289542429680234190, 1104728346087649278, 2143718817063112086, 1900525136953839406, 13, 2082211146922769958, 3215979158949223410, 3044438250903322174, 13, 1326134175931903158, 2306986509140883786, 1909847307620383966, 0, 17, 17, 203859656334741134, 5574081417801606, 17, 17, 744039526191177494, 518737052149514238, 17, 17, 6333633483865126, 6211106304199910, 788725255910672802, 292960324849216482, 1856473906682908670, 1739371855184932862, 17, 1068664978566328318, 1014578197491576830, 1711444810672451582, 17, 1829737137930391550, 1685560986971025406, 2738194176178671422, 17, 771909946947882878, 645651497482653694, 1504207523403091862, 159, 0, 17, 17, 17, 17, 9, 17, 17, 17, 17, 17, 17, 3323662524119930266, 3017418324744620034, 17, 17, 0, 17, 17, 17, 17, 159, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix282
  | decide +kernel

theorem ok_root_5_5_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_5.r T3_5.r T4_5.l T5_2.l suffix282 = some suffix288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.l.v) T1_11.r T2_5.r T3_5.r T4_5.l T5_2.l ([0, 9, 9, 9, 1199752281811946686, 1425345309774908162] ++ tail) = some tail from by
      intro tail
      rfl) suffix288
  | decide +kernel

theorem ok_root_5_5_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_5.r T3_5.r T4_5.l T5_2.r suffix288 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.r.v).add T4_5.l.v).add T5_2.r.v) T1_11.r T2_5.r T3_5.r T4_5.l T5_2.r ([0, 9, 6500810958539594, 21, 6852250901180278, 636767530565398070, 6228823454125942, 9, 565536012745829686, 21, 628181787728071918, 6650430077963774, 241409219669093282, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_5_5_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_5.r T3_5.r T4_5.r T5_2.l suffix302 = some suffix313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.l.v) T1_11.r T2_5.r T3_5.r T4_5.r T5_2.l ([0, 9, 9, 9, 9, 9, 9, 1938087568363399338, 2747931736815314162, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix313
  | decide +kernel

theorem ok_root_5_5_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_5.r T3_5.r T4_5.r T5_2.r suffix313 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_5.r.v).add T3_5.r.v).add T4_5.r.v).add T5_2.r.v) T1_11.r T2_5.r T3_5.r T4_5.r T5_2.r ([0, 9, 9, 32679310937467274, 9, 1162120658833737114, 1424198996298386494, 798058297152433694, 2270076123592419794, 1792483851995331546, 9, 501696199289306214, 9, 0, 9, 9, 9, 9, 9, 9, 205275127232653386, 9, 9, 9, 9, 826358364947450826, 555958064488369502, 9, 1271204547453430666, 9, 9, 9, 9, 1043075903072807234, 448512791648242482, 1470197069542966922, 2248304221405833114, 9, 268721337611307258, 9, 9, 0, 132532481614859186, 6317591787826310, 9, 491990217445886826, 9, 9, 9, 6950012871846290, 6792065164135026, 564693508278339418, 204212324689733858, 9, 21, 9, 132779373515212650, 258527331517419238, 33180559279730686, 1005268229843393886, 689770291740090150, 195996266999770126, 6704585604418830, 9, 528533525776505850, 6966866348428542, 6756378247024046, 159, 159, 7354573096233538, 7152653521783578, 583244382562142274, 258809588178520522, 0, 9, 9, 9, 9, 9, 9, 9, 2089915190556383538, 17, 17, 9, 9, 9, 9, 2405922357163819718, 2995277971383915902, 9, 3053448458265387606, 9, 9, 9, 9, 0, 9, 17, 9, 1352019596988851354, 1050041236680836690, 17, 17, 9, 9, 9, 9, 1864498071141325634, 17, 17, 9, 1189925723054676586, 9, 17, 159, 159, 2801247102235632866, 17, 1307638763615667658, 1023701181506226050, 2090522803875119870, 1856089641884538074, 9, 231910766349568562, 9, 1316645971460171362] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_5_5_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_5.v).add T3_5.v).add T4_5.v).add T5_2.v) T1_11 T2_5 T3_5 T4_5 T5_2 suffix110 = some suffix440 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_5 T3_5 T4_5 T5_2 suffix111 = some suffix440
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix120)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix114)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix114)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix113)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix112)
            · exact ok_root_5_5_2_b0
            · exact ok_root_5_5_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix114)
            · exact ok_root_5_5_2_b2
            · exact ok_root_5_5_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix114)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix114)
            · exact ok_root_5_5_2_b4
            · exact ok_root_5_5_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix114)
            · exact ok_root_5_5_2_b6
            · exact ok_root_5_5_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix118)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix116)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix115)
            · exact ok_root_5_5_2_b8
            · exact ok_root_5_5_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix117)
            · exact ok_root_5_5_2_b10
            · exact ok_root_5_5_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix119)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix118)
            · exact ok_root_5_5_2_b12
            · exact ok_root_5_5_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix119)
            · exact ok_root_5_5_2_b14
            · exact ok_root_5_5_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix128)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix124)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix122)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix121)
            · exact ok_root_5_5_2_b16
            · exact ok_root_5_5_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix123)
            · exact ok_root_5_5_2_b18
            · exact ok_root_5_5_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
            · exact ok_root_5_5_2_b20
            · exact ok_root_5_5_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix127)
            · exact ok_root_5_5_2_b22
            · exact ok_root_5_5_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix282)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix159)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix140)
            · exact ok_root_5_5_2_b24
            · exact ok_root_5_5_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix175)
            · exact ok_root_5_5_2_b26
            · exact ok_root_5_5_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix302)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix288)
            · exact ok_root_5_5_2_b28
            · exact ok_root_5_5_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix313)
            · exact ok_root_5_5_2_b30
            · exact ok_root_5_5_2_b31

theorem ok_root_5_5_3 : run_root_5_5 T5_3 suffix440 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_3 ([0, 5617838042692798, 1261014513351735922, 0, 21, 960054845504700414, 5920620024836094, 0, 17, 4518841962405022, 17, 905238904689258494, 1900525281336204734, 0, 5574373173587870, 17, 455704829121028094, 17, 6123570290355542, 21, 4598410777251198, 4748193047211518, 933478485959618558, 17, 1541402234941083646, 17, 17, 591512064395374590, 501370063713243134, 1207314287616323582, 1076798142602530814, 202783026771460094, 0, 17, 17, 17, 17, 17, 0, 6642393623719278, 0, 5904432603343450, 5240422671880190, 0, 167555328573115574, 21, 5922248613554738, 21, 21, 51116084699492350, 518554547003154430, 231129013581094206, 6598473497480710, 21, 5495431934586534, 5486901718560510, 21, 6441132277304098, 21, 5948507075005718, 0, 689489671463200762, 256862898546862490, 17, 492338195696625322, 17, 942034418481224666, 1243001416659954610, 1031332345557527790, 17, 17, 690206381244983594, 293647970586303178, 1576594078161409714, 1342310183263254626, 373806653707201582, 6678445914163994, 357168651403888778] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_5_5_4 : run_root_5_5 T5_4 suffix518 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_5_5_5 : run_root_5_5 T5_5 suffix518 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_5_5_6 : run_root_5_5 T5_6 suffix518 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_5_5_7 : run_root_5_5 T5_7 suffix518 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_5_5_8 : run_root_5_5 T5_8 suffix518 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_5_5_9 : run_root_5_5 T5_9 suffix518 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_5_5_10 : run_root_5_5 T5_10 suffix518 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_5_5_11 : run_root_5_5 T5_11 suffix518 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix97 = some suffix518 := by
  have h12 : allH [] run_root_5_5 suffix518 = some suffix518 := rfl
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

theorem ok_root_5_6 : run_root_5 T4_6 suffix518 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_6 ([0, 0, 2828266865924040690, 3449765048360904254, 3314769958489023826, 0, 3179548693789516630, 2828268270436394298, 2468833960077181502, 0, 17, 0, 2404930145646208762] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_5_7 : run_root_5 T4_7 suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_5_8 : run_root_5 T4_8 suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_5_9 : run_root_5 T4_9 suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_5_10 : run_root_5 T4_10 suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_5_11 : run_root_5 T4_11 suffix531 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix79 = some suffix531 := by
  have h12 : allH [] run_root_5 suffix531 = some suffix531 := rfl
  have h11 := prepend (f := run_root_5) ok_root_5_11 h12
  have h10 := prepend (f := run_root_5) ok_root_5_10 h11
  have h9 := prepend (f := run_root_5) ok_root_5_9 h10
  have h8 := prepend (f := run_root_5) ok_root_5_8 h9
  have h7 := prepend (f := run_root_5) ok_root_5_7 h8
  have h6 := prepend (f := run_root_5) ok_root_5_6 h7
  have h5 := prepend (f := run_root_5) ok_root_5_5 h6
  have h4 := prepend (f := run_root_5) ok_root_5_4 h5
  have h3 := prepend (f := run_root_5) ok_root_5_3 h4
  have h2 := prepend (f := run_root_5) ok_root_5_2 h3
  have h1 := prepend (f := run_root_5) ok_root_5_1 h2
  have h0 := prepend (f := run_root_5) ok_root_5_0 h1
  exact h0

theorem ok_root_6 : run_root T3_6 suffix531 = some suffix536 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 889639214790084410, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix536
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix536 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([1596274673613176838, 3362310611030511774, 2722746644524920838] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix539 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([1522224850761336490, 3546455971821786810, 2965518382574605450] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix542 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 1297467417770697646, 1532873140668486422] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix545 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 2398037886923446698, 0, 0, 21, 0, 0, 0, 0, 7058133258519698] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix556 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1892658319605112366, 1922698990822891262, 0, 0, 7627701596810350, 0, 21, 0, 6890358431287346, 376916182059446846, 21, 0, 0, 21, 21, 440618297363770034, 0, 0, 7268324903121486, 21, 21, 8091459289416110, 21, 21, 21, 7932403547874314, 0, 683605039159177230, 1597738461659607046, 0, 21, 350944615549722630, 2642660789141995526, 0, 21, 21, 21, 8010434246006290, 1061644651120818354, 0, 1859007918750298414, 0, 7847303723976970, 423334575515447790, 8730379844773634, 1949966819694444550, 13, 2029971150355150610, 13, 2696534681757582738, 0, 2561657078522720262, 3002921804133892102, 3327232279842910838, 3854276444644937934, 0, 0, 0, 0, 3255095384978596782, 3917661572451229702] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_11.v).add T2_5.v) T1_11 T2_5 L3 L4 L5 suffix0 = some suffix617 := by
  have h12 : allH [] run_root suffix617 = some suffix617 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0


end MUB6Joint.Seed0Native.Slab11_05
