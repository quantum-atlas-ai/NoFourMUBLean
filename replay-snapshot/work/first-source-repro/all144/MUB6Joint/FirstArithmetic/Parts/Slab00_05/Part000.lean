import MUB6Joint.FirstArithmetic.Parts.Slab00_05.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_0.v).add T2_5.v).add v.v) T1_0 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix137 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([8379509005519762, 0, 0, 13, 13, 0, 1742791905998362962, 2697467812421981954, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 3529876532916229850, 3718939756901385722, 4511969114653635374, 13, 3665573936524220170, 3863538729552315930, 4395201279961527302, 13, 3683526685987288282, 2660848931686917986, 3400028607957120106, 1724874822429858154, 2733355125923620850, 3328156023292737018, 2553202344803059626, 3355177646877226250, 0, 3463264407150343110, 0, 13, 3484405132129167186, 13, 13, 13, 0, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 3953135733961344234, 4611021935960199686, 4331526063833744174, 4610916683948490982, 13, 13, 4367251395299763322, 13, 4079614755124880674, 4611382678391767758, 4421923511470465974, 4611215759340274142, 13, 4259442080548201946, 13, 4421562871363290322, 3971651509462811606, 4611602555023298742, 4359005058166751798, 13, 13, 13, 4448184248060282018, 4421518891954553678, 13, 3709523539958040434, 4366450951563962066, 4249603651831776890, 13, 3953469985613570934, 4403280193165468446, 4610819661366657302, 13, 4222757975886226802, 3503013265920001698, 3854663472292340946, 4394550070597190866, 4466845158995968870, 13, 3736826612355188498, 4240781170312390330, 4231914708495713858, 3453500058289808882, 4043929005750715238, 4340603632050422638, 4611083595327799678, 13, 13, 13, 4241080237341164858, 0, 3846069775208620622, 4206252107179147358, 3889887427571271074, 3719969328790881030, 4242386474175496430, 3908090941829137810, 3954156595330335134, 4106416451058394178, 0, 4609249508027066114, 0, 4609866135944946518, 4610200232919794190, 4609215121831396706, 4609364552383890698, 4610437675698700974, 4609742732584027514, 4609812998299403554, 21, 4609979935088608230, 4610076769379304318, 0, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix137
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix137 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 13, 0, 13, 4474035965243181106, 13, 4321423751039461330, 13, 0, 0, 4608093062061721858, 4400022245773625866, 17, 4366037535434705210, 0, 4608494048169330410, 4608538020094748402, 4608336495867045218, 21, 4607786387648137202, 4607821657952970746, 4607707849834104458, 21, 13, 4608933337617450482, 4608014377716123546, 4607874400361416146, 4607936076108367346, 21, 21, 21, 21, 21, 21, 21, 21, 13, 4609469735797818818, 21, 21, 13, 4608792685609117514, 21, 21, 0, 4608748980315244130, 21, 21, 21, 21, 21, 21, 21, 4607928561142232458, 0, 21, 21, 21, 21, 21, 4437781506288336902] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix198 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2668887605384677130, 9, 3301990412157783078, 4210871009465592402, 0, 0, 17, 17, 21, 21, 21, 21, 0, 0, 0, 17, 21, 21, 4607880858864189866, 2767817169116399282] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix218 = some suffix282 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 9, 2199801705528986202, 2281262194124728994, 0, 13, 0, 1533567400742734778, 9, 1051268661033700830, 1596573054851960078, 2226216097963682754, 3189382696143523054, 0, 9, 13, 1659061835416382106, 13, 13, 13, 13, 0, 9, 2127866500846054210, 9, 2937881871332403746, 3018080249420868482, 3779799089975176494, 3406044559067940914, 9, 1612658098402078214, 0, 2127312089288051838, 2749353272214260998, 2378699570255314430, 3136046366332808822, 9, 9, 9, 3634412562120240130, 3071463111335816222, 4346086512159035174, 3071462257262627730, 4093778418794352038, 3635028678870280442, 4085990241971128802, 3814556461056457130, 4607681528417102538, 2794311422205872066, 9, 3325612255544420442, 0, 2830841085424954282, 3879553686860623070, 9, 0, 1613997058567798750, 1846483390496181638, 2540036856439086846, 3806784244944050578, 0, 4320289053962374438, 2722086479062116818] ++ tail) = some tail from by
      intro tail
      rfl) suffix282
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_5.v).add T3_4.v).add v.v) T1_0 T2_5 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix282 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([0, 0, 1813485391678524042, 13, 2191612543008414258, 2767896694730270546, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

noncomputable def run_root_4_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_5.v).add T3_4.v).add T4_1.v).add v.v) T1_0 T2_5 T3_4 T4_1 v

theorem ok_root_4_1_0 : run_root_4_1 T5_0 suffix289 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_0 ([3228993599216005118] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_4_1_1 : run_root_4_1 T5_1 suffix290 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_4_1_2 : run_root_4_1 T5_2 suffix290 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_4_1_3 : run_root_4_1 T5_3 suffix290 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_4_1_4 : run_root_4_1 T5_4 suffix290 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_4_1_5 : run_root_4_1 T5_5 suffix290 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_4_1_6 : run_root_4_1 T5_6 suffix290 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_4_1_7 : run_root_4_1 T5_7 suffix290 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_4_1_8 : run_root_4_1 T5_8 suffix290 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_4_1_9 : run_root_4_1 T5_9 suffix290 = some suffix291 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix291
  | decide +kernel

theorem ok_root_4_1_10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_5.l T3_4.l T4_1.l T5_10.l suffix292 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_5.l T3_4.l T4_1.l T5_10.l ([871846324933528582] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_4_1_10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_5.l T3_4.l T4_1.l T5_10.r suffix293 = some suffix300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_5.l T3_4.l T4_1.l T5_10.r ([0, 9, 9, 9, 8381916925594234, 189150024873855946, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix300
  | decide +kernel

theorem ok_root_4_1_10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_5.l T3_4.l T4_1.r T5_10.l suffix300 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_5.l T3_4.l T4_1.r T5_10.l ([0, 7243166041213890] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_4_1_10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_5.l T3_4.l T4_1.r T5_10.r suffix302 = some suffix313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_5.l T3_4.l T4_1.r T5_10.r ([0, 548070253979675742, 1106924861594660078, 466600410911767982, 1133695100693352014, 7897749960239858, 8600981774494838, 7514767940701050, 8213395613035814, 9, 1017081421437553314] ++ tail) = some tail from by
      intro tail
      rfl) suffix313
  | decide +kernel

theorem ok_root_4_1_10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_5.l T3_4.r T4_1.l T5_10.l suffix313 = some suffix313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_5.l T3_4.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix313
  | decide +kernel

theorem ok_root_4_1_10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_5.l T3_4.r T4_1.l T5_10.r suffix313 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_5.l T3_4.r T4_1.l T5_10.r ([8531656446954314] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

theorem ok_root_4_1_10_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_5.l T3_4.r T4_1.r T5_10.l suffix314 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_5.l T3_4.r T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

theorem ok_root_4_1_10_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_5.l T3_4.r T4_1.r T5_10.r suffix314 = some suffix322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_5.l T3_4.r T4_1.r T5_10.r ([0, 21, 8372284291066490, 21, 21, 21, 162128264119716066, 8706406226938226] ++ tail) = some tail from by
      intro tail
      rfl) suffix322
  | decide +kernel

theorem ok_root_4_1_10_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_5.r T3_4.l T4_1.l T5_10.l suffix322 = some suffix322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_5.r T3_4.l T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix322
  | decide +kernel

theorem ok_root_4_1_10_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_5.r T3_4.l T4_1.l T5_10.r suffix322 = some suffix323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_5.r T3_4.l T4_1.l T5_10.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix323
  | decide +kernel

theorem ok_root_4_1_10_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_5.r T3_4.l T4_1.r T5_10.l suffix323 = some suffix323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_5.r T3_4.l T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix323
  | decide +kernel

theorem ok_root_4_1_10_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_5.r T3_4.l T4_1.r T5_10.r suffix323 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_5.r T3_4.l T4_1.r T5_10.r ([2119562383443159346] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_4_1_10_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_5.r T3_4.r T4_1.l T5_10.l suffix324 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.l T2_5.r T3_4.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_4_1_10_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_5.r T3_4.r T4_1.l T5_10.r suffix324 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.l T2_5.r T3_4.r T4_1.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_4_1_10_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_5.r T3_4.r T4_1.r T5_10.l suffix324 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.l T2_5.r T3_4.r T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_4_1_10_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_5.r T3_4.r T4_1.r T5_10.r suffix324 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_0.l T2_5.r T3_4.r T4_1.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_4_1_10_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_5.l T3_4.l T4_1.l T5_10.l suffix324 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_5.l T3_4.l T4_1.l T5_10.l ([0, 13, 943455739704592770, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_4_1_10_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_5.l T3_4.l T4_1.l T5_10.r suffix332 = some suffix410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_5.l T3_4.l T4_1.l T5_10.r ([0, 1561398720100608466, 1994179038097263346, 1115137710942538546, 1723676938324118590, 13, 1107885092028095050, 71028447561640410, 243193954907905070, 9, 9, 9, 9, 1498488916777821818, 1886162818217027602, 13, 2786061202789243650, 0, 13, 13, 13, 2576947388926131294, 13, 13, 1105409405648751082, 13, 13, 13, 3153983940761831386, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2803319240134950246, 13, 1994029935324305738, 0, 13, 13, 13, 13, 13, 13, 13, 13, 0, 5, 125088979065248762, 5, 8039043129096554, 5, 13, 998954688710977554, 1841970933666126918, 13, 13, 684546178377431450, 5, 5, 13, 13, 5, 13, 5, 13, 3281271885057730490, 3019034625229203130, 3379919862143707226, 2903836541406090722, 13, 2732308277887338098] ++ tail) = some tail from by
      intro tail
      rfl) suffix410
  | decide +kernel

theorem ok_root_4_1_10_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_5.l T3_4.l T4_1.r T5_10.l suffix410 = some suffix424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_5.l T3_4.l T4_1.r T5_10.l ([0, 618563247929076410, 437341741481704510, 6724369789872386, 6064422555507106, 1740249688112715666, 1711702107262200122, 1945563179936074122, 13, 842217108982859826, 2504696280751392314, 2585074712806889162, 13, 1801914837458220154] ++ tail) = some tail from by
      intro tail
      rfl) suffix424
  | decide +kernel

theorem ok_root_4_1_10_b19_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_1.r.l T5_10.r.l suffix425 = some suffix457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_1.r.l T5_10.r.l ([0, 9, 9, 835984146876791234, 9, 7986256167036978, 8601509795727962, 7700340144072858, 8337450811042602, 9, 9, 9, 9, 9, 9, 9, 925195050439944514, 1551695770504391830, 1131494217994197578, 1965243675922017758, 115154048724256746, 1159355799413882546, 141621492653574266, 938036590178463742, 9, 9, 1974330920483116802, 9, 826854730435286402, 1183095853186664346, 880466917364028866, 1326779852316112930] ++ tail) = some tail from by
      intro tail
      rfl) suffix457
  | decide +kernel

theorem ok_root_4_1_10_b19_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_1.r.l T5_10.r.r suffix457 = some suffix483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_1.r.l T5_10.r.r ([0, 9, 1, 522415598410460310, 9, 567284108005543382, 1, 9, 9, 9, 9, 2452924473508720478, 1, 2866595417064140798, 369012191335256062, 1778435156450590718, 115, 1, 9, 9, 9, 9, 1822918252257733106, 9, 115, 2660621567161134334] ++ tail) = some tail from by
      intro tail
      rfl) suffix483
  | decide +kernel

theorem ok_root_4_1_10_b19_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_1.r.r T5_10.r.l suffix483 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_1.r.r T5_10.r.l ([0, 1236250054909983306, 1840127189781085270, 2452026876885294342, 7304489995761962, 215080486038592558, 276834191750986210, 871897370621181182, 9, 890124245457843930, 1363282843789449410, 1750205057233049882, 1792441040091446074, 2738811043058949958, 17, 3517317331090202262, 311896261352798498, 5879548469337982, 995303958547061210, 1477187713554456566, 2352052515114850162, 2892958389975161258, 2891846371504027618, 3450792985807657530, 1086999181400118770, 115, 1730410837664855682, 2289221202318604634] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_4_1_10_b19_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_1.r.r T5_10.r.r suffix511 = some suffix537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.l T4_1.r.r T5_10.r.r ([0, 1, 1, 972150136466173646, 1, 1651581625884979158, 1, 9, 9, 9, 2227902383729556218, 2723627264220384470, 1, 1, 115, 1, 1775629229072670718, 1, 3442809947273685938, 1, 3996215611485224030, 1, 115, 3065544757341474286, 1892595189034209278, 3709022195057143542] ++ tail) = some tail from by
      intro tail
      rfl) suffix537
  | decide +kernel

theorem ok_root_4_1_10_b19_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_1.r.l T5_10.r.l suffix537 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_1.r.l T5_10.r.l ([0, 21, 8337597850224866, 21, 8126388563814714, 21, 21, 21, 21, 8276750424429978, 8830543088002834, 8048017654691274, 8610537691830114, 8540152614504082, 21, 8355357410477770, 13, 7797038030751970, 7023317087676266, 6363841057656074, 13, 7823289273468914, 21, 7576938614949938, 13, 8241832247723602, 223389973228958994, 493086980351215942, 13, 8118327061210618, 7454480030057698, 7858765100082746] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_4_1_10_b19_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_1.r.l T5_10.r.r suffix569 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_1.r.l T5_10.r.r ([0, 8900075126221506, 594472866894416934, 8715151039679330, 513407764322299182, 8574757714708826, 90070104206297834, 8407520345369002, 8917178235169650, 9, 9, 432308739185092978, 1107883026050018082, 45034760076437498, 585466088379205994, 8847521756022858, 477379542678473186, 777825114393182206, 468372180729380406, 115, 405154204971081726, 8240755715402114, 8829587074083746, 115, 8583073248775222, 288194311317956874, 1238487810455620450, 115, 115, 8698465213360042, 486387128706197946, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_4_1_10_b19_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_1.r.r T5_10.r.l suffix602 = some suffix633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_1.r.r T5_10.r.l ([0, 21, 7897569852836282, 21, 7602703038470778, 21, 21, 21, 21, 21, 35412112737540018, 413256762477254666, 21, 21, 21, 6548371073148842, 115, 5739259431720946, 119, 21, 7295403592747130, 21, 6890731875027154, 313013365032547618, 115, 528544032318420242, 538016788202387354, 21, 7568451114468962, 21, 7181414423541354] ++ tail) = some tail from by
      intro tail
      rfl) suffix633
  | decide +kernel

theorem ok_root_4_1_10_b19_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_1.r.r T5_10.r.r suffix633 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.l T3_4.l.r T4_1.r.r T5_10.r.r ([0, 8556520650706006, 531421638745296574, 8406411292495406, 945426648933781502, 8249044667394570, 8802562779999262, 21, 8749330947140934, 621178156500408818, 1184443798615845902, 999101872293059186, 1580460961782664390, 8706629640669338, 423336097975003762, 8600853060589826, 468371681797917506, 115, 115, 115, 115, 115, 115, 119, 119, 115, 115, 115, 115, 115, 115, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_4_1_10_b19_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_1.r.l T5_10.r.l suffix666 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_1.r.l T5_10.r.l ([2137014274381064378] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_4_1_10_b19_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_1.r.l T5_10.r.r suffix667 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_1.r.l T5_10.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_4_1_10_b19_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_1.r.r T5_10.r.l suffix668 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_1.r.r T5_10.r.l ([2181557427452975498] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_4_1_10_b19_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_1.r.r T5_10.r.r suffix669 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.l T4_1.r.r T5_10.r.r ([0, 9, 9, 9, 9, 9, 9, 9, 3001783051550537898, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_4_1_10_b19_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_1.r.l T5_10.r.l suffix682 = some suffix683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_1.r.l T5_10.r.l ([1043308712244971322] ++ tail) = some tail from by
      intro tail
      rfl) suffix683
  | decide +kernel

theorem ok_root_4_1_10_b19_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_1.r.l T5_10.r.r suffix683 = some suffix707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_1.r.l T5_10.r.r ([0, 9, 9, 9, 9, 9, 477380306428565106, 9, 9, 9, 9, 1588828086356416234, 2075471099586005234, 450359322844456226, 1125898335126144906, 297122543304856906, 1008804590103652338, 9, 9, 9, 9, 9, 1408965915540984906, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix707
  | decide +kernel

theorem ok_root_4_1_10_b19_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_1.r.r T5_10.r.l suffix707 = some suffix708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_1.r.r T5_10.r.l ([700472061763131394] ++ tail) = some tail from by
      intro tail
      rfl) suffix708
  | decide +kernel

theorem ok_root_4_1_10_b19_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_1.r.r T5_10.r.r suffix708 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.l T2_5.l.r T3_4.l.r T4_1.r.r T5_10.r.r ([0, 9, 9, 1732907359916054530, 9, 495280226829629090, 999796961302161546, 693200875404383962, 1143823870528182498, 9, 9, 9, 1750671567990544194, 2264393267689630066, 2083559381998761890, 2606354148571019762, 359891282723018130, 1008751547115251818, 629693539050878426, 1301159629366163698, 9, 9, 9, 9, 1453825873990325354, 1859369004044473954, 1624733781023413386, 2030312018140223138] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_4_1_10_b19_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_1.r.l T5_10.r.l suffix736 = some suffix769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_1.r.l T5_10.r.l ([0, 2008930886650865914, 2873304908593286518, 2359894414314588514, 3080469551308000382, 13, 1933266893772201258, 1171481258889635906, 115, 13, 3396487672719124642, 2810254908508616330, 3778527994548607354, 13, 2302839139606444574, 1712300241378575778, 115, 13, 3332671242964896378, 17, 17, 13, 2431952129750948394, 17, 2621102695550208554, 13, 3760513477343422546, 17, 3679448267615291570, 13, 2990398843324819234, 13, 3035434152563419090] ++ tail) = some tail from by
      intro tail
      rfl) suffix769
  | decide +kernel

theorem ok_root_4_1_10_b19_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_1.r.l T5_10.r.r suffix769 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_1.r.l T5_10.r.r ([0, 3716470257969020926, 1, 3995094776831815678, 1, 115, 2749721919661195262, 115, 3001368941391659006, 4113196317170224034, 9, 4607866117504232622, 4608757886395125158, 115, 3790361320794046158, 115, 4185973752214171646, 4120800421806251310, 4003706505119575198, 1, 3179689585093385646, 5, 3269620298945379614, 3986122540127903742, 4607294948437895882, 4608129675398671362, 4463073846703737554, 4607883135845624854, 4066758355141524114, 4608121214446525790, 115, 4607716173487725950] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_4_1_10_b19_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_1.r.r T5_10.r.l suffix801 = some suffix829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_1.r.r T5_10.r.l ([0, 17, 3305648957394471890, 17, 17, 1666340218248661178, 115, 17, 1756410659721920150, 17, 3787534460043409826, 17, 17, 2017735775524058578, 115, 17, 1999605253619338346, 17, 17, 17, 17, 17, 17, 17, 17, 3143520024021731394, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix829
  | decide +kernel

theorem ok_root_4_1_10_b19_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_1.r.r T5_10.r.r suffix829 = some suffix859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.l T4_1.r.r T5_10.r.r ([0, 1, 1, 115, 1, 2198369747952001022, 1, 4607557816715676782, 1, 4607399161060117506, 1, 115, 4509502291738185726, 2522237545559068670, 4608128227542789854, 17, 1, 1, 3377706277593697382, 4246899902003060702, 17, 1, 4336972765256002226, 4607698186098412550, 17, 1, 115, 4607443142593359166, 3859591265253476954, 4607302151819758790] ++ tail) = some tail from by
      intro tail
      rfl) suffix859
  | decide +kernel

theorem ok_root_4_1_10_b19_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_1.r.l T5_10.r.l suffix859 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_1.r.l T5_10.r.l ([0, 13, 123, 411239337345328946, 115, 13, 13, 13, 6847318822955042, 13, 123, 13, 115, 13, 13, 133089283268781458, 13, 13, 13, 1351088623542413730, 13, 13, 437975063146432554, 13, 13, 13, 1927866094289151602, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_4_1_10_b19_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_1.r.l T5_10.r.r suffix889 = some suffix922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_1.r.l T5_10.r.r ([0, 115, 1264282441158237870, 115, 115, 7682629705865690, 8381330748349686, 115, 115, 115, 115, 115, 115, 123, 123, 115, 115, 1667487834526718962, 5, 1819611754116685198, 2523328585758940750, 393822859530607202, 5, 194943256931343242, 1281074579145497806, 123, 123, 115, 115, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix922
  | decide +kernel

theorem ok_root_4_1_10_b19_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_1.r.r T5_10.r.l suffix922 = some suffix955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_1.r.r T5_10.r.l ([0, 572669634703443842, 115, 1103390385581508570, 119, 6012102487860890, 6337137030858890, 167442425657706162, 5514745606187274, 1104446233640961306, 115, 1405378168217785618, 127, 483587202168415370, 159600707763832250, 663177033512146042, 302941839821919682, 17, 1909534178212891050, 17, 17, 761592121426618018, 536271402996959402, 17, 1243001665726654698, 1909534933469693258, 2260815266275649306, 17, 2621102613670021026, 13, 1122056012994586058, 1396212640344867986, 1513218003534497314] ++ tail) = some tail from by
      intro tail
      rfl) suffix955
  | decide +kernel

theorem ok_root_4_1_10_b19_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_1.r.r T5_10.r.r suffix955 = some suffix988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.l T3_4.l.r T4_1.r.r T5_10.r.r ([0, 115, 115, 115, 115, 115, 115, 119, 119, 115, 115, 115, 115, 115, 115, 119, 115, 2332871843331792070, 2972865615926198270, 2756209684050750458, 3440755710995603374, 698664211232316402, 1424547352177286710, 1396123430680509454, 1910104357484068694, 115, 115, 127, 115, 123, 115, 119, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix988
  | decide +kernel

theorem ok_root_4_1_10_b19_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_1.r.l T5_10.r.l suffix988 = some suffix989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_1.r.l T5_10.r.l ([2887722150644352662] ++ tail) = some tail from by
      intro tail
      rfl) suffix989
  | decide +kernel

theorem ok_root_4_1_10_b19_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_1.r.l T5_10.r.r suffix989 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_1.r.l T5_10.r.r ([0, 9, 9, 9, 9, 3046846544204179226, 9, 115, 3334816842905324718, 9, 9, 9, 4607840511521507322, 9, 4607576319736653938, 4608226449086818810, 4607674351777793626, 4608618450382416250, 3918738245459548910, 4608270652789434858, 9, 9, 9, 9, 4113241255414015050, 9, 4364989668252677258, 4608715163928545082] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_4_1_10_b19_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_1.r.r T5_10.r.l suffix1017 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_1.r.r T5_10.r.l ([0, 3413860162681697410, 3887256032102643434, 4409031121916794706, 2405669865256719214, 3054345913586496818, 2801449761687729126, 3490631650990093778, 9, 3055150438270284826, 3360990399379182658, 17, 17, 17, 17, 3535333564460516818, 17, 17, 4517118204723180682, 17, 3251792441643864502, 4102787734781727310, 4030729505574974414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_4_1_10_b19_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_1.r.r T5_10.r.r suffix1040 = some suffix1072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.l T4_1.r.r T5_10.r.r ([0, 9, 9, 4607936125656652154, 4608546745761925842, 115, 4194849289054931642, 4193693298608150714, 4608687379802188602, 9, 9, 9, 9, 9, 3708162510109038178, 9, 4607382496683354322, 4608041507975580202, 17, 4607891768412080698, 3742498987214117870, 4607980055558294066, 4309951450524199010, 4607786258279041618, 9, 9, 4607681572004583218, 9, 4607726342181958922, 4608442184682497978, 4607514806838588890, 4608226397220915226] ++ tail) = some tail from by
      intro tail
      rfl) suffix1072
  | decide +kernel

theorem ok_root_4_1_10_b19_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_1.r.l T5_10.r.l suffix1072 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_1.r.l T5_10.r.l ([0, 13, 13, 13, 1569403311351985046, 13, 13, 790790749912294190, 13, 13, 2155161318661476846, 13, 1380955814410850590, 13, 13, 2423710653071778726, 13, 13, 13, 13, 13, 2802483611913548134, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_4_1_10_b19_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_1.r.l T5_10.r.r suffix1096 = some suffix1129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_1.r.l T5_10.r.r ([0, 2569690503844595614, 123, 115, 115, 123, 2494369481984993198, 123, 123, 9, 9, 2587822644589204594, 9, 1705949057084699198, 2183567231628788954, 1660697522172482126, 2174401556670989594, 123, 123, 123, 123, 13, 123, 123, 123, 3465154647775285742, 3943010041952937266, 3653804360333668870, 131, 13, 3065591787233370790, 2371017656912433414, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix1129
  | decide +kernel

theorem ok_root_4_1_10_b19_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_1.r.r T5_10.r.l suffix1129 = some suffix1156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_1.r.r T5_10.r.l ([0, 1559674833144861454, 1757956361326154630, 1829297074516832982, 2225692602261304330, 943191858051486390, 835422125957600038, 1104881640044688014, 1005987165776818910, 2307914184186073598, 2577733985689924270, 1416676748182696182, 1632444764047536390, 2207133251073553182, 2702168561386910630, 17, 2945362176962024706, 13, 1631341002015695678, 1720902821402997414, 1891819704825295622, 13, 3027113837476925742, 3377796268012073302, 13, 2064086787687805198, 2288734605479153846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1156
  | decide +kernel

theorem ok_root_4_1_10_b19_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_1.r.r T5_10.r.r suffix1156 = some suffix1189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_0.r.r T2_5.l.r T3_4.l.r T4_1.r.r T5_10.r.r ([0, 115, 115, 127, 115, 123, 115, 119, 115, 2749644187530384546, 3182323101349222130, 3046503273239123162, 3483747273437116234, 1750461531205341782, 131, 2020237455130620542, 131, 123, 115, 127, 115, 123, 115, 127, 115, 4040440829603287582, 131, 4328142890736808726, 127, 2550616284240318630, 123, 2955214366938493070, 127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1189
  | decide +kernel

theorem ok_root_4_1_10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_0.r T2_5.l T3_4.l T4_1.r T5_10.r suffix424 = some suffix1189 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.r T2_5.l T3_4.l T4_1.r T5_10.r suffix425 = some suffix1189
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix736)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix666)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix537)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix483)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix457)
            · exact ok_root_4_1_10_b19_b0
            · exact ok_root_4_1_10_b19_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix511)
            · exact ok_root_4_1_10_b19_b2
            · exact ok_root_4_1_10_b19_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix602)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix569)
            · exact ok_root_4_1_10_b19_b4
            · exact ok_root_4_1_10_b19_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix633)
            · exact ok_root_4_1_10_b19_b6
            · exact ok_root_4_1_10_b19_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix682)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix668)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix667)
            · exact ok_root_4_1_10_b19_b8
            · exact ok_root_4_1_10_b19_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix669)
            · exact ok_root_4_1_10_b19_b10
            · exact ok_root_4_1_10_b19_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix707)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix683)
            · exact ok_root_4_1_10_b19_b12
            · exact ok_root_4_1_10_b19_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix708)
            · exact ok_root_4_1_10_b19_b14
            · exact ok_root_4_1_10_b19_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix988)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix859)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix801)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix769)
            · exact ok_root_4_1_10_b19_b16
            · exact ok_root_4_1_10_b19_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix829)
            · exact ok_root_4_1_10_b19_b18
            · exact ok_root_4_1_10_b19_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix922)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix889)
            · exact ok_root_4_1_10_b19_b20
            · exact ok_root_4_1_10_b19_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix955)
            · exact ok_root_4_1_10_b19_b22
            · exact ok_root_4_1_10_b19_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1072)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1017)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix989)
            · exact ok_root_4_1_10_b19_b24
            · exact ok_root_4_1_10_b19_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1040)
            · exact ok_root_4_1_10_b19_b26
            · exact ok_root_4_1_10_b19_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1129)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1096)
            · exact ok_root_4_1_10_b19_b28
            · exact ok_root_4_1_10_b19_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1156)
            · exact ok_root_4_1_10_b19_b30
            · exact ok_root_4_1_10_b19_b31

theorem ok_root_4_1_10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_5.l T3_4.r T4_1.l T5_10.l suffix1189 = some suffix1190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_0.r T2_5.l T3_4.r T4_1.l T5_10.l ([800009055767586066] ++ tail) = some tail from by
      intro tail
      rfl) suffix1190
  | decide +kernel

theorem ok_root_4_1_10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_5.l T3_4.r T4_1.l T5_10.r suffix1190 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_0.r T2_5.l T3_4.r T4_1.l T5_10.r ([0, 8162196183509018, 8944824896989618, 990791226957252210, 13, 575906355802544338, 13, 1670404449871340578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_4_1_10_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_5.l T3_4.r T4_1.r T5_10.l suffix1198 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_0.r T2_5.l T3_4.r T4_1.r T5_10.l ([6504167815030394] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_05
