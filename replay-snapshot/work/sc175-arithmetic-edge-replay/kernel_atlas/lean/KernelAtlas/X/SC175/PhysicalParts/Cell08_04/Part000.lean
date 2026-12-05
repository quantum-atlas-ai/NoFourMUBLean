import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell08_04
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_4.v).add v.v) T1_8 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix1 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([17, 2786525717736308742, 17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix5 = some suffix21 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([3246389676804260862, 0, 1, 0, 0, 3655464740193357830, 3772663359786405894, 4096868988145012742, 0, 1, 1, 0, 0, 3745439018820702214, 3997701423590780934, 3398644281801195526] ++ tail) = some tail from by
      intro tail
      rfl) suffix21
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix21 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3182578540233541426, 4493808381841547746, 0, 0, 4448133294436560974, 4609638230754652270, 4610226859667518198, 4609866272127299854, 4609233669887915122, 0, 3961278437543661574, 4267373017768873990, 4608943433765311094, 0, 4187244929199534454, 4610190765622538726, 4609611244422681970, 4195762970333714354, 0, 4069610509328445446, 4519881502472269830, 4015302920939819014, 4015574800775000766, 4132633207016706222, 4609285802662769454, 4609048360324296910, 4609777357241005098, 4609531204817760686, 0, 0, 3907286099167794306, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix53 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3502070548813539010, 9, 3564707080548247802, 0, 0, 0, 9, 3843542421899319490, 4608591082282702418, 4607620849481019886, 0, 4131921296629954482, 0, 3352956316098951690, 3627368030846826298] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix68 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3735475134855751730, 3807497209514158386, 9, 9, 3260875838047910562, 5, 9, 2867159560810656558, 2714266069467361614, 2659888297584021510] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix78 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3452205841067469042, 3442899368491698738, 2921518762852374050, 5, 17, 5, 5, 9, 2353679092244018498, 2765402028917126690, 2747202415596328426] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix89 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([3871366702105106842, 0, 3317405715501820290, 0, 2857572257500957666, 9, 2876359939104011594, 2786384652040876806, 5, 1669111434798904954, 5, 0, 5, 2813053266805452806, 2188756567677131386, 0, 0, 2991435283276230790, 3082531119471792134, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_4.v).add T3_8.v).add v.v) T1_8 T2_4 T3_8 v L5

noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_8.v).add T4_0.v).add v.v) T1_8 T2_4 T3_8 T4_0 v

theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix110 = some suffix228 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_0 ([0, 2902582642886889614, 3832808695305220102, 2990741579690793074, 0, 3508998859344704094, 3671835531776970758, 4121312144173576198, 2523664436006680042, 2938268134580130278, 2937384591087203810, 3450812626693263894, 2937977889279914982, 3397757862624022534, 3788859049139556358, 3742499670848406746, 4607339650920464462, 4174844746443170718, 2963948998172612354, 0, 87, 87, 1215, 1215, 1215, 87, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 1215, 87, 87, 87, 1215, 87, 3404730007580059506, 0, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 1215, 4201866738200555966, 4157902625174614022, 3459406263547024442, 0, 3842866789897580550, 3762328912633729030, 1215, 1215, 1215, 1215, 1215, 1215, 3690403148447739910, 3474020152201179254, 3519451183237959686, 3905754761575510022, 3798217246782287878, 4328644268822958086, 4140252920953311238, 1215, 1215, 1215, 1215, 1215, 1215, 4103894956928135174, 3969353526545649670, 4275070853494910982, 3905873195567058950, 3816415916945993734, 4400491099852615686, 1215, 3796543020475815194, 4607331141885907126, 4012715906238768054, 4202850994414866438] ++ tail) = some tail from by
      intro tail
      rfl) suffix228
  | decide +kernel

theorem ok_root_8_0_1 : run_root_8_0 T5_1 suffix228 = some suffix443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_1 ([0, 3600990879683395590, 1, 2947908134455058438, 4608420604631416858, 1, 0, 3537482882739146758, 1, 1, 0, 215, 215, 215, 215, 215, 215, 215, 215, 1, 1, 1, 2984173746547322886, 215, 215, 215, 1215, 215, 215, 215, 215, 215, 215, 215, 3483633106306936838, 1, 1215, 1, 1215, 215, 215, 215, 3272684276640911366, 3564223803526868998, 3465838327334084614, 3389294879979114502, 1, 3591473541850279942, 1, 4230438705395408902, 4033097341159645190, 4607769947486331006, 4311626361004498950, 0, 87, 87, 87, 215, 87, 87, 215, 215, 87, 3763022469446688774, 1215, 3987771798680608774, 1215, 3529169411308130310, 1215, 215, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 0, 3835448632525094918, 1, 215, 215, 215, 215, 215, 215, 1, 1, 1, 1, 215, 3466496287353454878, 215, 215, 87, 87, 87, 4042262149045486094, 87, 87, 87, 215, 87, 3736351625550455214, 87, 1, 87, 3443793571522732710, 87, 215, 0, 1215, 215, 1215, 215, 215, 215, 215, 215, 1215, 1215, 1215, 1215, 215, 215, 1215, 215, 87, 87, 1215, 1215, 87, 87, 1215, 215, 1215, 1215, 1215, 1215, 1215, 215, 1215, 215, 0, 215, 215, 215, 215, 215, 215, 215, 215, 1, 1, 215, 215, 215, 215, 4608669911673987462, 4429114577944011142, 4608182359552639582, 4608740108770378158, 215, 215, 215, 215, 4608942470122864646, 1, 1, 1, 215, 215, 215, 215, 3915600027324276742, 1, 3861855692582223878, 3799384882936414214, 4266397459542704134, 4015039279559843846, 0, 1, 1, 1, 1, 3434883129391809102, 1, 4042631584944160830, 1, 3637536316371427542, 1, 0, 3923769160793116678, 1, 4607225375093777054, 4608398250093707390, 4607866841462317110, 4221660084341964806, 0, 4303251789385089030, 0, 3753866075644628998, 3700270747033018374, 3996524366269374470, 1, 3461826334796898310] ++ tail) = some tail from by
      intro tail
      rfl) suffix443
  | decide +kernel

theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix443 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_2 ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_8_0_5 : run_root_8_0 T5_5 suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix445 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_8_0 : run_root_8 T4_0 suffix110 = some suffix445 := by
  have h12 : allH [] run_root_8_0 suffix445 = some suffix445 := rfl
  have h11 := prepend (f := run_root_8_0) ok_root_8_0_11 h12
  have h10 := prepend (f := run_root_8_0) ok_root_8_0_10 h11
  have h9 := prepend (f := run_root_8_0) ok_root_8_0_9 h10
  have h8 := prepend (f := run_root_8_0) ok_root_8_0_8 h9
  have h7 := prepend (f := run_root_8_0) ok_root_8_0_7 h8
  have h6 := prepend (f := run_root_8_0) ok_root_8_0_6 h7
  have h5 := prepend (f := run_root_8_0) ok_root_8_0_5 h6
  have h4 := prepend (f := run_root_8_0) ok_root_8_0_4 h5
  have h3 := prepend (f := run_root_8_0) ok_root_8_0_3 h4
  have h2 := prepend (f := run_root_8_0) ok_root_8_0_2 h3
  have h1 := prepend (f := run_root_8_0) ok_root_8_0_1 h2
  have h0 := prepend (f := run_root_8_0) ok_root_8_0_0 h1
  exact h0

theorem ok_root_8_1 : run_root_8 T4_1 suffix445 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix447 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix447 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix447 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix447 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([3290525486668585990, 2011257065016172262] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix449 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix449 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix449 = some suffix449 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix449
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix449 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([1309910493388863050, 7267155242220074] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix451 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([0, 5, 2237075633144328646, 719135726628763770, 1071052407439357610, 0, 1748728185483615082, 0, 5, 979817494904306010] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_4.v).add T3_8.v).add T4_11.v).add v.v) T1_8 T2_4 T3_8 T4_11 v

theorem ok_root_8_11_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_8.l T4_11.l T5_0.l suffix462 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_8.l T4_11.l T5_0.l ([2407256395977060830] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_8_11_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_8.l T4_11.l T5_0.r suffix463 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_8.l T4_11.l T5_0.r ([2750003875744739334] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_8_11_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_8.l T4_11.r T5_0.l suffix464 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_8.l T4_11.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_8_11_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_8.l T4_11.r T5_0.r suffix464 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_8.l T4_11.r T5_0.r ([2929664694072627206] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_8_11_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_8.r T4_11.l T5_0.l suffix465 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.l T3_8.r T4_11.l T5_0.l ([1651012315085559506] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_8_11_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_8.r T4_11.l T5_0.r suffix466 = some suffix467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.l T3_8.r T4_11.l T5_0.r ([1876882008643203678] ++ tail) = some tail from by
      intro tail
      rfl) suffix467
  | decide +kernel

theorem ok_root_8_11_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_8.r T4_11.r T5_0.l suffix467 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.l T3_8.r T4_11.r T5_0.l ([2145968636948756138] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_8_11_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_8.r T4_11.r T5_0.r suffix468 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.l T3_8.r T4_11.r T5_0.r ([2398812206444572918] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_8_11_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_8.l T4_11.l T5_0.l suffix469 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_8.l T4_11.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_8_11_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_8.l T4_11.l T5_0.r suffix469 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_8.l T4_11.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_8_11_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_8.l T4_11.r T5_0.l suffix469 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_8.l T4_11.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_8_11_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_8.l T4_11.r T5_0.r suffix469 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_8.l T4_11.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_8_11_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_8.r T4_11.l T5_0.l suffix469 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.l T2_4.r T3_8.r T4_11.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_8_11_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_8.r T4_11.l T5_0.r suffix469 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.l T2_4.r T3_8.r T4_11.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_8_11_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_8.r T4_11.r T5_0.l suffix469 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.l T2_4.r T3_8.r T4_11.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_8_11_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_8.r T4_11.r T5_0.r suffix469 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_4.r.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.l T2_4.r T3_8.r T4_11.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_8_11_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_8.l T4_11.l T5_0.l suffix469 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_8.l T4_11.l T5_0.l ([0, 5, 5, 5, 5, 5, 5, 2577926799925179270] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_8_11_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_8.l T4_11.l T5_0.r suffix477 = some suffix490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_8.l T4_11.l T5_0.r ([0, 5, 5, 3029393405558386694, 5, 3415718446681845766, 3452221451744169990, 5, 2795877833845239814, 2956782284021166230, 3191469730715586566, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix490
  | decide +kernel

theorem ok_root_8_11_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_8.l T4_11.r T5_0.l suffix490 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_8.l T4_11.r T5_0.l ([0, 2973848331022758566, 3252293251423531814] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_8_11_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.l T3_8.l T4_11.r T5_0.r suffix493 = some suffix506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.l T3_8.l T4_11.r T5_0.r ([0, 3262552936810459142, 3281067751584927750, 3698571449644920838, 3546208898865418246, 3842703384967983110, 3735341830417358854, 3635727106366590982, 3591525520316207110, 4318960045652430958, 4059003367268999174, 3519055427972878342, 3483623872798126086] ++ tail) = some tail from by
      intro tail
      rfl) suffix506
  | decide +kernel

theorem ok_root_8_11_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_8.r T4_11.l T5_0.l suffix506 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_8.r T2_4.l T3_8.r T4_11.l T5_0.l ([0, 5, 5, 5, 5, 9, 1380875399201265674, 5, 5, 1794494317607835634, 1758781943714838122, 5, 710278490007247146, 1389513317167757642, 1191662616430811330, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_8_11_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_8.r T4_11.l T5_0.r suffix523 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_8.r T2_4.l T3_8.r T4_11.l T5_0.r ([0, 5, 5, 2029639392380842854, 2417479939570790566, 5, 1219255616644454018, 1426987465985487914, 5, 5, 5, 1462725837517223138, 1868663998434407078, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 663, 5, 663, 2516001120220869086, 663, 663, 663, 663, 5, 5, 663, 5, 663, 5, 663, 663, 0, 5, 5, 5, 2912910246332198918, 5, 1994993486377357766, 2021312757172793966, 2319050589759074430, 5, 5, 5, 5, 5, 5, 5, 2588870503493267942, 2822732983759163398, 3021066534189953054, 1544651493297091358, 2012735206396842854, 1976513744670290502, 2336924010806751710, 5, 5, 5, 3110901435701055494, 5, 5, 5, 2706148828586455046, 458775307353061402, 756600723260462666, 0, 5, 5, 663, 1174478744488769026, 5, 224790814390220898, 23, 23, 5, 5, 23, 5, 23, 5, 23, 23, 663, 663, 663, 663, 663, 663, 23, 23, 663, 663, 663, 663, 663, 663, 23, 23, 1143602943010796802, 5, 5, 2903718603624697862, 5, 1678534294072456546, 2075469782487921350] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_8_11_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_8.r T4_11.r T5_0.l suffix638 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_8.r T2_4.l T3_8.r T4_11.r T5_0.l ([0, 2235829574803551682, 2613534135594571210, 1713781333676136402, 2037636084136204210, 2037996444777445034, 2172207657311983642, 2289406749200561778, 2900889695627523754, 1713368063332841794, 1632487919274301594, 2055149268552030562, 2082223685824141474, 2649738519466955938, 2001730187606677314, 2415463541121677122] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_8_11_0_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.l suffix655 = some suffix656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.l ([2461378592899068622] ++ tail) = some tail from by
      intro tail
      rfl) suffix656
  | decide +kernel

theorem ok_root_8_11_0_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.r suffix656 = some suffix657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.r ([2849223624068337670] ++ tail) = some tail from by
      intro tail
      rfl) suffix657
  | decide +kernel

theorem ok_root_8_11_0_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.l suffix657 = some suffix658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.l ([2982996327777956438] ++ tail) = some tail from by
      intro tail
      rfl) suffix658
  | decide +kernel

theorem ok_root_8_11_0_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.r suffix658 = some suffix659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.r ([3253809371443589126] ++ tail) = some tail from by
      intro tail
      rfl) suffix659
  | decide +kernel

theorem ok_root_8_11_0_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.l suffix659 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.l ([1678095373831968306] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_8_11_0_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.r suffix660 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.r ([1858863031656641366] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_8_11_0_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.l suffix661 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.l ([2100906295345862146] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_8_11_0_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.r suffix662 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.r ([2353626315938067078] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_8_11_0_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.l suffix663 = some suffix664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix664
  | decide +kernel

theorem ok_root_8_11_0_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.r suffix664 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.r ([3101310716846157830] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_8_11_0_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.l suffix665 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_8_11_0_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.r suffix665 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.r ([3353002577799680006] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_8_11_0_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.l suffix666 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.l ([2164475174286464042] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_8_11_0_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.r suffix667 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.r ([2543269128634888518] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_8_11_0_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.l suffix668 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.l T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.l ([2551248528458175494] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_8_11_0_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.r suffix669 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.l T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.r ([2966080260409389174] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_8_11_0_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.l suffix670 = some suffix703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.l ([0, 2614237183271236390, 2830752369329828222, 3036925122549117638, 87, 2029094712739992890, 2155546813795398550, 2352861618233906482, 87, 5, 5, 5, 3397696015355080718, 5, 5, 2614096681821492134, 2821560812605272566, 663, 87, 3387586095326687910, 87, 663, 87, 663, 87, 5, 5, 3441976290188456350, 3645068505322991622, 663, 663, 663, 3019455313536348598] ++ tail) = some tail from by
      intro tail
      rfl) suffix703
  | decide +kernel

theorem ok_root_8_11_0_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.r suffix703 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 5, 3227577911262769158, 3407063133627994118, 3434365605677182982, 5, 2921724429328953350, 3074131089535528990, 3182480608298889222, 87, 87, 87, 87, 87, 87, 87, 87, 3281331204778471430, 3362650445481013254, 87, 87, 2831437357218000966, 3038852800721776646, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_8_11_0_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.l suffix736 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.l ([0, 3500035503116137142, 87, 3841667235084596038, 4436054244805447710, 2703588570315732274, 87, 3081271166643991874, 87, 3626355894561796446, 3761863457712754694, 4166497338912395270, 2964832429996348318, 3235285481579082110, 3342515026324616086, 3734433489542443270, 3868600854814200662, 87, 17, 87, 2946189557511992754, 87, 3359870035969570338, 87, 4138957406686146806, 4139651323995516934, 4580168918310981750, 3225509319633859518, 3662560295840116982, 3697587231305298950, 4382011014892056750] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_8_11_0_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.r suffix767 = some suffix800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 3690288885037256710, 3654628897438535686, 3995988654118277126, 3888376591221395462, 3433838929881452550, 87, 3807004801162244102, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix800
  | decide +kernel

theorem ok_root_8_11_0_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.l suffix800 = some suffix833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.l ([0, 23, 1498311702133831082, 1857799807678568170, 1876104241034884490, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 663, 87, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix833
  | decide +kernel

theorem ok_root_8_11_0_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.r suffix833 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.r ([0, 1642852719632839714, 87, 87, 87, 23, 1071668876170753226, 23, 87, 2093063020165984950, 2372716265765597414, 2434910367739015726, 2732582405616431150, 23, 1697405247317603086, 23, 23, 87, 87, 87, 87, 23, 87, 23, 87, 2084178640039309990, 2427049054237093974, 87, 87, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_8_11_0_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.l suffix866 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.l ([0, 2145608220473218786, 87, 2451387068492109538, 1215, 23, 23, 1992450734669674498, 1215, 2388802523042010514, 2569148620708197278, 2685574163216233874, 2955869202616759182, 23, 23, 2208605855878100722, 23, 2208306994873685906, 87, 2630972845277222826, 87, 23, 23, 2037135119150569682, 87, 2487556439790900738, 2775927347272946598, 2901232665945888266, 3351504633393329054, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_8_11_0_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.r suffix899 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 2821701386977145254, 87, 3298423721403871510, 87, 23, 2399136356954534358, 1215, 1215, 87, 87, 87, 87, 23, 87, 87, 87, 87, 87, 87, 87, 23, 23, 23, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_8_11_0_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.l suffix932 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.l ([3001511043454202278] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_8_11_0_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.r suffix933 = some suffix934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.r ([3290329556459286534] ++ tail) = some tail from by
      intro tail
      rfl) suffix934
  | decide +kernel

theorem ok_root_8_11_0_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.l suffix934 = some suffix935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.l ([3716497801023058134] ++ tail) = some tail from by
      intro tail
      rfl) suffix935
  | decide +kernel

theorem ok_root_8_11_0_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.r suffix935 = some suffix936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.r ([3699410064536604678] ++ tail) = some tail from by
      intro tail
      rfl) suffix936
  | decide +kernel

theorem ok_root_8_11_0_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.l suffix936 = some suffix937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.l ([2164299097924695218] ++ tail) = some tail from by
      intro tail
      rfl) suffix937
  | decide +kernel

theorem ok_root_8_11_0_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.r suffix937 = some suffix966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.r ([0, 5, 5, 2714080656593252638, 2948557353114210310, 23, 23, 23, 23, 5, 5, 23, 23, 5, 2741914343632130054, 23, 3074649016252411910, 23, 23, 23, 23, 5, 5, 5, 3146557252777373702, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix966
  | decide +kernel

theorem ok_root_8_11_0_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.l suffix966 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_8.r.r T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.l ([2766920027759072338] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_8_11_0_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.r suffix967 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_8.r.r T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.r ([0, 3064913178879062166, 3209326679004213254, 3474186986162475014, 3474581995180838918, 23, 23, 23, 3155152005370966022, 5, 3254309924598525958, 3474292333422112774, 3465609937465864198, 23, 23, 23, 3254178317799788550, 3343925120920956934, 3407370447513694214, 3816055877794549766, 87, 23, 23, 23, 23, 3361983397030080518, 3398336945870802950, 3717205161286463494, 3672599435574292486, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_8_11_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.r.v) T1_8.r T2_4.l T3_8.r T4_11.r T5_0.r suffix654 = some suffix1000 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_4.l T3_8.r T4_11.r T5_0.r suffix655 = some suffix1000
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
            · exact ok_root_8_11_0_b23_b0
            · exact ok_root_8_11_0_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix658)
            · exact ok_root_8_11_0_b23_b2
            · exact ok_root_8_11_0_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
            · exact ok_root_8_11_0_b23_b4
            · exact ok_root_8_11_0_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
            · exact ok_root_8_11_0_b23_b6
            · exact ok_root_8_11_0_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
            · exact ok_root_8_11_0_b23_b8
            · exact ok_root_8_11_0_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
            · exact ok_root_8_11_0_b23_b10
            · exact ok_root_8_11_0_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_8_11_0_b23_b12
            · exact ok_root_8_11_0_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_8_11_0_b23_b14
            · exact ok_root_8_11_0_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix932)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix800)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix703)
            · exact ok_root_8_11_0_b23_b16
            · exact ok_root_8_11_0_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix767)
            · exact ok_root_8_11_0_b23_b18
            · exact ok_root_8_11_0_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix833)
            · exact ok_root_8_11_0_b23_b20
            · exact ok_root_8_11_0_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix899)
            · exact ok_root_8_11_0_b23_b22
            · exact ok_root_8_11_0_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix933)
            · exact ok_root_8_11_0_b23_b24
            · exact ok_root_8_11_0_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix935)
            · exact ok_root_8_11_0_b23_b26
            · exact ok_root_8_11_0_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix937)
            · exact ok_root_8_11_0_b23_b28
            · exact ok_root_8_11_0_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
            · exact ok_root_8_11_0_b23_b30
            · exact ok_root_8_11_0_b23_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_04
