import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_08.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix3129 = some suffix3131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_6 ([0, 1721174409990905774] ++ tail) = some tail from by
      intro tail
      rfl) suffix3131
  | decide +kernel

theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix3131 = some suffix3131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3131
  | decide +kernel

theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix3131 = some suffix3131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3131
  | decide +kernel

theorem ok_root_8_8_9 : run_root_8_8 T5_9 suffix3131 = some suffix3131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3131
  | decide +kernel

theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix3131 = some suffix3131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3131
  | decide +kernel

theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix3131 = some suffix3131 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3131
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix2618 = some suffix3131 := by
  have h12 : allH [] run_root_8_8 suffix3131 = some suffix3131 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

theorem ok_root_8_9 : run_root_8 T4_9 suffix3131 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix3133 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix3133 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix146 = some suffix3133 := by
  have h12 : allH [] run_root_8 suffix3133 = some suffix3133 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_8.v).add T3_9.v).add v.v) T1_5 T2_8 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix3133 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix3133 = some suffix3135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3135
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix3135 = some suffix3135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3135
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix3135 = some suffix3135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3135
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix3135 = some suffix3135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3135
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix3135 = some suffix3135 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3135
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix3135 = some suffix3139 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([4377002157168410630, 0, 3916618754936775770, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3139
  | decide +kernel

noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_9.v).add T4_7.v).add v.v) T1_5 T2_8 T3_9 T4_7 v

theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix3139 = some suffix3139 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3139
  | decide +kernel

theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix3139 = some suffix3140 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_1 ([2220270782510445206] ++ tail) = some tail from by
      intro tail
      rfl) suffix3140
  | decide +kernel

theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix3140 = some suffix3141 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_2 ([3264333647363014662] ++ tail) = some tail from by
      intro tail
      rfl) suffix3141
  | decide +kernel

theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix3141 = some suffix3145 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_3 ([0, 4096868988145012742, 3772663359786405894, 3655464740193357830] ++ tail) = some tail from by
      intro tail
      rfl) suffix3145
  | decide +kernel

theorem ok_root_9_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.l T4_7.l T5_4.l suffix3146 = some suffix3157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.l T4_7.l T5_4.l ([0, 3898665929338904998, 3853542650069282822, 3979774883183751174, 3763813027039711294, 3907339941464551430, 4114487588917444614, 3844649525581873158, 3592812580398072254, 4151026043902091270, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3157
  | decide +kernel

theorem ok_root_9_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.l T4_7.l T5_4.r suffix3157 = some suffix3184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.l T4_7.l T5_4.r ([0, 3682405186617164842, 3817583544031887974, 3583202850023540306, 3493526680904426110, 3281778333953320226, 4609768641198678150, 4339060418099508698, 3952788290002108662, 3853524380857672770, 3128897838782653754, 2687496697496140218, 3011865821088867482, 2705612250740615050, 0, 895, 895, 3453135021842825758, 3236847890888156298, 895, 895, 895, 895, 895, 3362438980015495530, 3390141801689056142, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3184
  | decide +kernel

theorem ok_root_9_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.l T4_7.r T5_4.l suffix3184 = some suffix3219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.l T4_7.r T5_4.l ([0, 3682397488657240070, 3700508335178780678, 3502289104085143558, 3416817322218262534, 3610611938376216582, 3407924056089243654, 3763207534487474182, 3862242565670662150, 3628064704522735622, 3673407675874463750, 3511225763291680774, 3565699507456339974, 3408561085403992070, 2652071731207860478, 17, 2931303039404568582, 3709480869131841542, 0, 459, 459, 459, 459, 459, 459, 459, 459, 895, 459, 459, 459, 459, 3218971619955142662, 3511783520898052102, 3174058168589733894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3219
  | decide +kernel

theorem ok_root_9_7_4_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.l suffix3220 = some suffix3253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.l ([0, 459, 1127, 459, 459, 459, 1127, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 895, 1127, 459, 571, 459, 1127, 459, 459, 459, 895, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3253
  | decide +kernel

theorem ok_root_9_7_4_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.r suffix3253 = some suffix3286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.r ([0, 1127, 1127, 571, 367, 1127, 1127, 1127, 1127, 1127, 1127, 571, 571, 1127, 1127, 459, 1127, 571, 571, 571, 571, 1127, 1127, 1127, 571, 895, 1127, 571, 571, 1127, 1127, 459, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix3286
  | decide +kernel

theorem ok_root_9_7_4_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.l suffix3286 = some suffix3319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3319
  | decide +kernel

theorem ok_root_9_7_4_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.r suffix3319 = some suffix3352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.r ([0, 571, 367, 571, 367, 1127, 571, 571, 571, 459, 367, 459, 367, 459, 1127, 459, 571, 571, 367, 571, 367, 571, 571, 571, 571, 459, 571, 459, 571, 459, 571, 459, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix3352
  | decide +kernel

theorem ok_root_9_7_4_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.l suffix3352 = some suffix3353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.l ([3565755798597329054] ++ tail) = some tail from by
      intro tail
      rfl) suffix3353
  | decide +kernel

theorem ok_root_9_7_4_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.r suffix3353 = some suffix3354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.r ([3227893468057600998] ++ tail) = some tail from by
      intro tail
      rfl) suffix3354
  | decide +kernel

theorem ok_root_9_7_4_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.l suffix3354 = some suffix3387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3387
  | decide +kernel

theorem ok_root_9_7_4_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.r suffix3387 = some suffix3420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.r ([0, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 459, 1127, 459, 1127, 459, 1127, 459, 1127, 1127, 1127, 459, 1127, 1127, 1127, 1127, 1127, 459, 1127, 459, 459, 459, 1127, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3420
  | decide +kernel

theorem ok_root_9_7_4_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.l suffix3420 = some suffix3453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3453
  | decide +kernel

theorem ok_root_9_7_4_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.r suffix3453 = some suffix3486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.r ([0, 1127, 1127, 459, 1127, 1127, 1127, 459, 1127, 4608344846872437662, 5, 459, 1127, 1127, 1127, 459, 1127, 895, 1127, 459, 571, 1127, 1127, 459, 1127, 895, 895, 459, 895, 1127, 5, 459, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix3486
  | decide +kernel

theorem ok_root_9_7_4_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.l suffix3486 = some suffix3519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3519
  | decide +kernel

theorem ok_root_9_7_4_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.r suffix3519 = some suffix3552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.r ([0, 459, 571, 459, 571, 459, 459, 459, 459, 459, 1127, 459, 1127, 459, 459, 459, 459, 459, 571, 459, 571, 459, 459, 459, 459, 459, 571, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3552
  | decide +kernel

theorem ok_root_9_7_4_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.l suffix3552 = some suffix3575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3575
  | decide +kernel

theorem ok_root_9_7_4_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.r suffix3575 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.r ([4069741143529087502] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_9_7_4_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.l suffix3576 = some suffix3609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3609
  | decide +kernel

theorem ok_root_9_7_4_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.r suffix3609 = some suffix3642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.r ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3642
  | decide +kernel

theorem ok_root_9_7_4_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.l suffix3642 = some suffix3674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.l ([0, 895, 895, 895, 571, 1127, 1127, 459, 1127, 895, 895, 459, 459, 459, 1127, 459, 459, 895, 895, 895, 571, 17, 17, 1127, 895, 895, 895, 571, 17, 17, 459, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix3674
  | decide +kernel

theorem ok_root_9_7_4_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.r suffix3674 = some suffix3707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.r ([0, 571, 571, 571, 571, 1127, 1127, 571, 571, 895, 571, 571, 571, 1127, 1127, 1127, 571, 999557232642272194, 571, 571, 571, 1127, 1127, 1127, 571, 895, 895, 571, 571, 1127, 1399929033755516214, 1127, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix3707
  | decide +kernel

theorem ok_root_9_7_4_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.l suffix3707 = some suffix3740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.l ([0, 459, 571, 459, 571, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 17, 571, 571, 571, 1127, 1127, 1127, 571, 459, 571, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3740
  | decide +kernel

theorem ok_root_9_7_4_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.r suffix3740 = some suffix3773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.r ([0, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 459, 571, 459, 571, 459, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 459, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix3773
  | decide +kernel

theorem ok_root_9_7_4_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.l suffix3773 = some suffix3774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.l ([2787046479283004286] ++ tail) = some tail from by
      intro tail
      rfl) suffix3774
  | decide +kernel

theorem ok_root_9_7_4_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.r suffix3774 = some suffix3775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.r ([2210612115840534402] ++ tail) = some tail from by
      intro tail
      rfl) suffix3775
  | decide +kernel

theorem ok_root_9_7_4_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.l suffix3775 = some suffix3796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 1127, 1127, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3796
  | decide +kernel

theorem ok_root_9_7_4_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.r suffix3796 = some suffix3827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.r ([0, 1127, 1127, 1127, 571, 1127, 1127, 1127, 1127, 459, 1127, 459, 459, 459, 1127, 459, 459, 1127, 1127, 1127, 571, 1127, 1127, 459, 1127, 459, 571, 459, 1127, 459, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix3827
  | decide +kernel

theorem ok_root_9_7_4_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.l suffix3827 = some suffix3860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.l ([0, 459, 895, 459, 459, 459, 459, 459, 459, 459, 895, 459, 459, 459, 459, 459, 459, 895, 895, 459, 895, 895, 895, 459, 459, 895, 895, 459, 459, 895, 895, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3860
  | decide +kernel

theorem ok_root_9_7_4_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.r suffix3860 = some suffix3893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.r ([0, 895, 895, 571, 571, 895, 1127, 459, 1127, 895, 895, 459, 895, 895, 5, 459, 895, 895, 895, 571, 571, 895, 5, 895, 895, 895, 895, 895, 895, 895, 895, 459, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix3893
  | decide +kernel

theorem ok_root_9_7_4_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.l suffix3893 = some suffix3926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3926
  | decide +kernel

theorem ok_root_9_7_4_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.r suffix3926 = some suffix3959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.r ([0, 459, 571, 459, 571, 459, 459, 459, 459, 459, 571, 459, 459, 459, 459, 459, 459, 571, 571, 459, 571, 459, 571, 459, 459, 459, 571, 459, 571, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3959
  | decide +kernel

theorem ok_root_9_7_4_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.l suffix3959 = some suffix3980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 17, 459, 459, 459, 17, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix3980
  | decide +kernel

theorem ok_root_9_7_4_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.r suffix3980 = some suffix4003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.r ([0, 1127, 1127, 459, 1127, 459, 1127, 5, 5, 459, 459, 459, 459, 2228512165392115698, 459, 1127, 459, 1127, 5, 459, 1127, 459, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix4003
  | decide +kernel

theorem ok_root_9_7_4_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.l suffix4003 = some suffix4034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix4034
  | decide +kernel

theorem ok_root_9_7_4_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.r suffix4034 = some suffix4067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.r ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix4067
  | decide +kernel

theorem ok_root_9_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.l T4_7.r T5_4.r suffix3219 = some suffix4067 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_9.l T4_7.r T5_4.r suffix3220 = some suffix4067
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3642)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3420)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3352)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
            · exact ok_root_9_7_4_b3_b0
            · exact ok_root_9_7_4_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3319)
            · exact ok_root_9_7_4_b3_b2
            · exact ok_root_9_7_4_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3353)
            · exact ok_root_9_7_4_b3_b4
            · exact ok_root_9_7_4_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3387)
            · exact ok_root_9_7_4_b3_b6
            · exact ok_root_9_7_4_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3453)
            · exact ok_root_9_7_4_b3_b8
            · exact ok_root_9_7_4_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3519)
            · exact ok_root_9_7_4_b3_b10
            · exact ok_root_9_7_4_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3575)
            · exact ok_root_9_7_4_b3_b12
            · exact ok_root_9_7_4_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3609)
            · exact ok_root_9_7_4_b3_b14
            · exact ok_root_9_7_4_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3827)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3773)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3674)
            · exact ok_root_9_7_4_b3_b16
            · exact ok_root_9_7_4_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3740)
            · exact ok_root_9_7_4_b3_b18
            · exact ok_root_9_7_4_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3774)
            · exact ok_root_9_7_4_b3_b20
            · exact ok_root_9_7_4_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3796)
            · exact ok_root_9_7_4_b3_b22
            · exact ok_root_9_7_4_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3860)
            · exact ok_root_9_7_4_b3_b24
            · exact ok_root_9_7_4_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3926)
            · exact ok_root_9_7_4_b3_b26
            · exact ok_root_9_7_4_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3980)
            · exact ok_root_9_7_4_b3_b28
            · exact ok_root_9_7_4_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4034)
            · exact ok_root_9_7_4_b3_b30
            · exact ok_root_9_7_4_b3_b31

theorem ok_root_9_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.r T4_7.l T5_4.l suffix4067 = some suffix4068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.r T4_7.l T5_4.l ([3772982953922986062] ++ tail) = some tail from by
      intro tail
      rfl) suffix4068
  | decide +kernel

theorem ok_root_9_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.r T4_7.l T5_4.r suffix4068 = some suffix4069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.r T4_7.l T5_4.r ([3426205782958482366] ++ tail) = some tail from by
      intro tail
      rfl) suffix4069
  | decide +kernel

theorem ok_root_9_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.r T4_7.r T5_4.l suffix4069 = some suffix4073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.r T4_7.r T5_4.l ([0, 1, 1, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4073
  | decide +kernel

theorem ok_root_9_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.r T4_7.r T5_4.r suffix4073 = some suffix4142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.r T4_7.r T5_4.r ([0, 3435160205504987406, 3155901844533109606, 3354174817333063686, 3057060147184140782, 3111032973922370006, 3646754810221142022, 3538659434658079270, 3443961443554164742, 0, 459, 1127, 459, 459, 459, 1127, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 1, 3399324922930651182, 17, 2480687355852236266, 17, 1850746357852415378, 17, 2732959304022353218, 2877505697249128454, 0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 17, 2427101557245027182] ++ tail) = some tail from by
      intro tail
      rfl) suffix4142
  | decide +kernel

theorem ok_root_9_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.l T4_7.l T5_4.l suffix4142 = some suffix4145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.l T4_7.l T5_4.l ([0, 4222213799671431174, 4321679680196984838] ++ tail) = some tail from by
      intro tail
      rfl) suffix4145
  | decide +kernel

theorem ok_root_9_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.l T4_7.l T5_4.r suffix4145 = some suffix4151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.l T4_7.l T5_4.r ([0, 4609171382853296438, 5, 4609725021543563862, 5, 3971040183232233950] ++ tail) = some tail from by
      intro tail
      rfl) suffix4151
  | decide +kernel

theorem ok_root_9_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.l T4_7.r T5_4.l suffix4151 = some suffix4160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.l T4_7.r T5_4.l ([0, 4005997517625843718, 3816846796562599942, 3745201769306587142, 3601034225176907782, 4557640757423346266, 3601193069119582214, 3637554955099836422, 3380841568019992582] ++ tail) = some tail from by
      intro tail
      rfl) suffix4160
  | decide +kernel

theorem ok_root_9_7_4_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_7.r.l T5_4.r.l suffix4161 = some suffix4175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_7.r.l T5_4.r.l ([0, 21, 459, 459, 459, 459, 459, 895, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix4175
  | decide +kernel

theorem ok_root_9_7_4_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_7.r.l T5_4.r.r suffix4175 = some suffix4194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_7.r.l T5_4.r.r ([0, 21, 21, 4607831056532038518, 5, 459, 5, 895, 5, 459, 895, 5, 5, 459, 5, 895, 5, 459, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4194
  | decide +kernel

theorem ok_root_9_7_4_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_7.r.r T5_4.r.l suffix4194 = some suffix4217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_7.r.r T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix4217
  | decide +kernel

theorem ok_root_9_7_4_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_7.r.r T5_4.r.r suffix4217 = some suffix4250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_7.r.r T5_4.r.r ([0, 459, 4391016898269152858, 459, 4111794150265333370, 459, 459, 459, 459, 21, 4282930592944014938, 459, 4057750954695034490, 459, 5, 459, 459, 459, 895, 459, 459, 459, 459, 459, 459, 459, 5, 459, 3751506433285630018, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix4250
  | decide +kernel

theorem ok_root_9_7_4_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_7.r.l T5_4.r.l suffix4250 = some suffix4255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_7.r.l T5_4.r.l ([0, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix4255
  | decide +kernel

theorem ok_root_9_7_4_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_7.r.l T5_4.r.r suffix4255 = some suffix4256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_7.r.l T5_4.r.r ([4609320779808469446] ++ tail) = some tail from by
      intro tail
      rfl) suffix4256
  | decide +kernel

theorem ok_root_9_7_4_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_7.r.r T5_4.r.l suffix4256 = some suffix4278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_7.r.r T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix4278
  | decide +kernel

theorem ok_root_9_7_4_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_7.r.r T5_4.r.r suffix4278 = some suffix4309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_7.r.r T5_4.r.r ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix4309
  | decide +kernel

theorem ok_root_9_7_4_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_7.r.l T5_4.r.l suffix4309 = some suffix4309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_7.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4309
  | decide +kernel

theorem ok_root_9_7_4_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_7.r.l T5_4.r.r suffix4309 = some suffix4310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_7.r.l T5_4.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4310
  | decide +kernel

theorem ok_root_9_7_4_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_7.r.r T5_4.r.l suffix4310 = some suffix4311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_7.r.r T5_4.r.l ([4473299906281054214] ++ tail) = some tail from by
      intro tail
      rfl) suffix4311
  | decide +kernel

theorem ok_root_9_7_4_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_7.r.r T5_4.r.r suffix4311 = some suffix4312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_7.r.r T5_4.r.r ([4607190371428140154] ++ tail) = some tail from by
      intro tail
      rfl) suffix4312
  | decide +kernel

theorem ok_root_9_7_4_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_7.r.l T5_4.r.l suffix4312 = some suffix4312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_7.r.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4312
  | decide +kernel

theorem ok_root_9_7_4_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_7.r.l T5_4.r.r suffix4312 = some suffix4312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_7.r.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4312
  | decide +kernel

theorem ok_root_9_7_4_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_7.r.r T5_4.r.l suffix4312 = some suffix4313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_7.r.r T5_4.r.l ([4606095226430881798] ++ tail) = some tail from by
      intro tail
      rfl) suffix4313
  | decide +kernel

theorem ok_root_9_7_4_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_7.r.r T5_4.r.r suffix4313 = some suffix4314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_7.r.r T5_4.r.r ([4587504598607991342] ++ tail) = some tail from by
      intro tail
      rfl) suffix4314
  | decide +kernel

theorem ok_root_9_7_4_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_7.r.l T5_4.r.l suffix4314 = some suffix4333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_7.r.l T5_4.r.l ([0, 895, 895, 459, 459, 459, 459, 459, 459, 895, 459, 895, 459, 895, 895, 459, 459, 895, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix4333
  | decide +kernel

theorem ok_root_9_7_4_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_7.r.l T5_4.r.r suffix4333 = some suffix4353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_7.r.l T5_4.r.r ([0, 895, 895, 895, 895, 895, 459, 895, 895, 895, 459, 5, 895, 895, 895, 895, 459, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix4353
  | decide +kernel

theorem ok_root_9_7_4_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_7.r.r T5_4.r.l suffix4353 = some suffix4380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_7.r.r T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix4380
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_08
