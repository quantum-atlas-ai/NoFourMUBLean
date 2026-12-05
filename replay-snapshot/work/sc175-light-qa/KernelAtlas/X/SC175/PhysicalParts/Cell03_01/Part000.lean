import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell03_01
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_1.v).add v.v) T1_3 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7056136882907514, 1849229032129063354, 2047334639317445170, 0, 0, 13, 0, 0, 3538087687457622698, 4322395719250143498, 3137504815587190242, 944155056845074430, 0, 1939204266684566654, 25843040168161278, 3519768392459083782, 0, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_1.v).add T3_1.v).add v.v) T1_3 T2_1 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix19 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix20 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([0, 1273903094280507390, 7992286578368414, 0, 0, 13, 13, 13, 0, 872273907664105470, 1326160563963530614, 1451962286791154434, 0, 2759281611145448678, 13, 2326469854898759994, 0, 7838454409621182, 7010631118265686, 21, 6678916881406322, 7196529856166514, 21, 7055110210861298, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

noncomputable def run_root_1_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_1.v).add T4_6.v).add v.v) T1_3 T2_1 T3_1 T4_6 v

theorem ok_root_1_6_0 : run_root_1_6 T5_0 suffix45 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_1_6_1 : run_root_1_6 T5_1 suffix45 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_1_6_2 : run_root_1_6 T5_2 suffix45 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_1_6_3 : run_root_1_6 T5_3 suffix45 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_1_6_4 : run_root_1_6 T5_4 suffix45 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_6 T5_4 ([0, 0, 4178447656169356822, 3462428091602800598, 3503365597416148878, 3192493700581130238, 3282970819500539790, 0, 3228479740487929102, 9, 3111614951673900294, 3039425888687213402, 0, 1742045684521078606, 1931135828795403534, 196965044128320758, 728425036069530514, 1143304737830145814, 1525996786443988190, 7770008548543450, 215160046012558170, 0, 2075224937829829522, 9, 9, 1787153045971348322, 9, 719571966011165282, 9, 0, 2949854255685312246, 0, 0, 413977028491308750, 1062337371575594150, 7673277697706706, 7959356392852138, 7831796266781154, 0, 1463069983639685930, 1778278088759593490, 269352942626073114, 782763218541750618, 8144267544357274] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_1_6_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_1.l T3_1.l T4_6.l T5_5.l suffix90 = some suffix203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_1.l T3_1.l T4_6.l T5_5.l ([0, 4078871485900348378, 13, 2169450796719872966, 13, 0, 1435, 767, 767, 1435, 767, 767, 767, 1435, 1435, 767, 767, 623, 623, 767, 767, 1435, 3426989250553069494, 1435, 0, 767, 767, 767, 767, 767, 767, 767, 1435, 767, 767, 767, 767, 3674044497581592158, 13, 13, 4124057015847476154, 4078607603831237018, 0, 623, 623, 623, 623, 623, 13, 391, 391, 391, 391, 391, 13, 0, 623, 391, 391, 391, 0, 4223624390082158038, 1435, 4349971469971955278, 767, 623, 623, 623, 623, 13, 3417955508576534526, 1435, 3318929350854434734, 1435, 4250733948734545414, 4340344147077979142, 4377089824725737086, 4484648450960694326, 623, 391, 623, 623, 3282882824361426942, 1435, 3210869442565873582, 1435, 0, 1435, 767, 767, 623, 1435, 767, 767, 1435, 1435, 1435, 1435, 391, 13, 4592273047830411794, 4609856515670300682, 391, 391, 391, 391, 13, 1435, 1435, 1435, 1435, 3521221177363246774, 3538501103267572610] ++ tail) = some tail from by
      intro tail
      rfl) suffix203
  | decide +kernel

theorem ok_root_1_6_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_1.l T3_1.l T4_6.l T5_5.r suffix203 = some suffix215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_1.l T3_1.l T4_6.l T5_5.r ([0, 3942848704588654482, 13, 0, 1435, 767, 1435, 13, 391, 1435, 1435, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix215
  | decide +kernel

theorem ok_root_1_6_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_1.l T3_1.l T4_6.r T5_5.l suffix215 = some suffix300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_1.l T3_1.l T4_6.r T5_5.l ([0, 4565766020442758082, 4502174666845104362, 4143070181239844062, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 3683510566058813962, 4611207607084361066, 3746533640554909118, 4133429252002851658, 4458419058208278906, 4610977998848752482, 4610428183828543570, 0, 767, 767, 767, 767, 767, 767, 767, 767, 3174726511086132966, 767, 3075577186763103806, 767, 17, 4610960398080949318, 767, 3373131013496069910, 767, 3291996096272457302, 767, 17, 3783019739996405582, 3638860914977439366, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 4601654080493214506, 1435, 767, 767, 767, 3683853725355551106, 4611533247435989966, 3593666434411048390, 4079685123699862258, 4269408826346907826] ++ tail) = some tail from by
      intro tail
      rfl) suffix300
  | decide +kernel

theorem ok_root_1_6_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_1.l T3_1.l T4_6.r T5_5.r suffix300 = some suffix307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_1.l T3_1.l T4_6.r T5_5.r ([0, 4609750979709895686, 4610209329484652670, 4609970993985462870, 4258981666029961222, 4123907482694870786, 4610943261506937702] ++ tail) = some tail from by
      intro tail
      rfl) suffix307
  | decide +kernel

theorem ok_root_1_6_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_1.l T3_1.r T4_6.l T5_5.l suffix307 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_1.l T3_1.r T4_6.l T5_5.l ([0, 0, 623, 1435, 1435, 1435, 623, 623, 623, 623, 623, 623, 0, 623, 1435, 623, 1435, 0, 1435, 1435, 767, 767, 1435, 1435, 1210481307694714046, 767, 1435, 623, 623, 623, 623, 623, 623, 623, 623, 1435, 1435, 1435, 1435, 1435, 1435, 1435, 1435, 0, 767, 767, 767, 1435, 767, 767, 767, 623, 1435, 767, 767, 623, 1435, 623, 767, 1435, 767, 767, 1435, 1435, 1435, 7250867513482302, 6397518618950330, 97727866249476954, 0, 1435, 623, 1435, 1435, 1435, 1435, 2228451873254346302, 2579696175999815414, 0, 623, 623, 623, 623, 623, 623, 623, 623, 1435, 1435, 391, 391, 391, 391, 623, 391, 391, 391, 1435, 773711351626698158, 623, 0, 623, 1435, 391, 1435, 623, 623, 623, 1435, 1435, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 0, 623, 623, 623, 623, 623, 623, 623, 623, 1435, 1435, 1435, 1435, 1435, 623, 1435, 1435, 391, 391, 623, 391, 623, 391, 623, 391, 1958482632892837534, 623, 2003492361146568214, 1435, 623, 623, 1079973727063764214, 623, 0, 623, 623, 623, 767, 623, 623, 623, 623, 1435, 1435, 1435, 1435, 1435, 1435, 1435, 1435, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 1435, 1435, 391, 391, 623, 391, 7294942845221602, 0, 623, 1435, 6679942556571794, 391, 391, 391, 391, 623, 6380935884183442, 1435, 1435, 7638320631994946, 0, 623, 623, 623, 623, 623, 1435, 623, 1435, 1435, 1435, 1435, 1435, 1435, 391, 391, 391, 391, 623, 391, 623, 623, 623, 391, 623, 1435, 1435, 1435, 1435, 1435, 1471917036927152126, 1741512075205144198, 1733267269584285214, 1516974208209054154, 197145424164801566, 0, 1435, 1435, 1435, 1435, 1435, 1435, 1435, 1435] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_1_6_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_1.l T3_1.r T4_6.l T5_5.r suffix552 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_1.l T3_1.r T4_6.l T5_5.r ([0, 0, 767, 767, 5, 2136069626087536666, 0, 1435, 767, 1435, 767, 1435, 1435, 1435, 1435, 391, 3536457143603651270, 391, 1435, 391, 391, 391, 1435, 1435, 1435, 1435, 391, 1435, 1435, 2910412797755207990, 5781810478716778, 0, 1435, 391, 391, 1435, 1435, 1435, 1435, 1435, 0, 1435, 1435, 0, 1435] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_1_6_5_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.l T3_1.r.l T4_6.r.l T5_5.l.l suffix598 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.l T3_1.r.l T4_6.r.l T5_5.l.l ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 9, 767, 767, 767, 9, 767, 9, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_1_6_5_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.l T3_1.r.l T4_6.r.l T5_5.l.r suffix627 = some suffix656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.l T3_1.r.l T4_6.r.l T5_5.l.r ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix656
  | decide +kernel

theorem ok_root_1_6_5_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.l T3_1.r.l T4_6.r.r T5_5.l.l suffix656 = some suffix657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.l T3_1.r.l T4_6.r.r T5_5.l.l ([2291450719840209194] ++ tail) = some tail from by
      intro tail
      rfl) suffix657
  | decide +kernel

theorem ok_root_1_6_5_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.l T3_1.r.l T4_6.r.r T5_5.l.r suffix657 = some suffix676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.l T3_1.r.l T4_6.r.r T5_5.l.r ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix676
  | decide +kernel

theorem ok_root_1_6_5_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.l T3_1.r.r T4_6.r.l T5_5.l.l suffix676 = some suffix677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.l T3_1.r.r T4_6.r.l T5_5.l.l ([737370971911002546] ++ tail) = some tail from by
      intro tail
      rfl) suffix677
  | decide +kernel

theorem ok_root_1_6_5_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.l T3_1.r.r T4_6.r.l T5_5.l.r suffix677 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.l T3_1.r.r T4_6.r.l T5_5.l.r ([0, 767, 767, 767, 767, 767, 767, 6943962396153962, 767, 767, 767, 767, 767, 767, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_1_6_5_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.l T3_1.r.r T4_6.r.r T5_5.l.l suffix692 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.l T3_1.r.r T4_6.r.r T5_5.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_1_6_5_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.l T3_1.r.r T4_6.r.r T5_5.l.r suffix693 = some suffix703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.l T3_1.r.r T4_6.r.r T5_5.l.r ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix703
  | decide +kernel

theorem ok_root_1_6_5_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.r T3_1.r.l T4_6.r.l T5_5.l.l suffix703 = some suffix704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.r T3_1.r.l T4_6.r.l T5_5.l.l ([2309446933457988594] ++ tail) = some tail from by
      intro tail
      rfl) suffix704
  | decide +kernel

theorem ok_root_1_6_5_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.r T3_1.r.l T4_6.r.l T5_5.l.r suffix704 = some suffix705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.r T3_1.r.l T4_6.r.l T5_5.l.r ([2480300788832794634] ++ tail) = some tail from by
      intro tail
      rfl) suffix705
  | decide +kernel

theorem ok_root_1_6_5_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.r T3_1.r.l T4_6.r.r T5_5.l.l suffix705 = some suffix706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.r T3_1.r.l T4_6.r.r T5_5.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix706
  | decide +kernel

theorem ok_root_1_6_5_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.r T3_1.r.l T4_6.r.r T5_5.l.r suffix706 = some suffix707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.r T3_1.r.l T4_6.r.r T5_5.l.r ([2624822284604713138] ++ tail) = some tail from by
      intro tail
      rfl) suffix707
  | decide +kernel

theorem ok_root_1_6_5_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.r T3_1.r.r T4_6.r.l T5_5.l.l suffix707 = some suffix708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.r T3_1.r.r T4_6.r.l T5_5.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix708
  | decide +kernel

theorem ok_root_1_6_5_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.r T3_1.r.r T4_6.r.l T5_5.l.r suffix708 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.r T3_1.r.r T4_6.r.l T5_5.l.r ([827460307536452050] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_1_6_5_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.r T3_1.r.r T4_6.r.r T5_5.l.l suffix709 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.l T2_1.l.r T3_1.r.r T4_6.r.r T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_1_6_5_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.r T3_1.r.r T4_6.r.r T5_5.l.r suffix709 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.l T2_1.l.r T3_1.r.r T4_6.r.r T5_5.l.r ([1372497086237247578] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_1_6_5_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.l T3_1.r.l T4_6.r.l T5_5.l.l suffix710 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.l T3_1.r.l T4_6.r.l T5_5.l.l ([0, 767, 623, 767, 767, 623, 623, 767, 767, 2129540425694424478, 767, 9, 767, 1300632465079192750, 1435, 9, 767, 623, 623, 2075585328535153918, 767, 623, 623, 1125027444372597762, 767, 2048502072220429734, 1435, 2102527744282299710, 767, 1201570908412783790, 1435, 9, 1219594197504617502] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_1_6_5_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.l T3_1.r.l T4_6.r.l T5_5.l.r suffix743 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.l T3_1.r.l T4_6.r.l T5_5.l.r ([0, 767, 767, 767, 767, 623, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 623, 767, 767, 767, 623, 391, 767, 767, 767, 767, 767, 767, 1435, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_1_6_5_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.l T3_1.r.l T4_6.r.r T5_5.l.l suffix776 = some suffix777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.l T3_1.r.l T4_6.r.r T5_5.l.l ([2030453253843675290] ++ tail) = some tail from by
      intro tail
      rfl) suffix777
  | decide +kernel

theorem ok_root_1_6_5_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.l T3_1.r.l T4_6.r.r T5_5.l.r suffix777 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.l T3_1.r.l T4_6.r.r T5_5.l.r ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_1_6_5_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.l T3_1.r.r T4_6.r.l T5_5.l.l suffix810 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.l T3_1.r.r T4_6.r.l T5_5.l.l ([224123604104853818] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_1_6_5_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.l T3_1.r.r T4_6.r.l T5_5.l.r suffix811 = some suffix844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.l T3_1.r.r T4_6.r.l T5_5.l.r ([0, 623, 767, 767, 767, 1435, 1435, 767, 767, 1435, 767, 767, 767, 1435, 1435, 1435, 767, 623, 623, 767, 767, 623, 623, 7067064723642410, 767, 1435, 1435, 767, 767, 1435, 1435, 1435, 1435] ++ tail) = some tail from by
      intro tail
      rfl) suffix844
  | decide +kernel

theorem ok_root_1_6_5_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.l T3_1.r.r T4_6.r.r T5_5.l.l suffix844 = some suffix845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.l T3_1.r.r T4_6.r.r T5_5.l.l ([827676237017098274] ++ tail) = some tail from by
      intro tail
      rfl) suffix845
  | decide +kernel

theorem ok_root_1_6_5_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.l T3_1.r.r T4_6.r.r T5_5.l.r suffix845 = some suffix878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.l T3_1.r.r T4_6.r.r T5_5.l.r ([0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 7462828259875186, 767, 767, 767] ++ tail) = some tail from by
      intro tail
      rfl) suffix878
  | decide +kernel

theorem ok_root_1_6_5_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.r T3_1.r.l T4_6.r.l T5_5.l.l suffix878 = some suffix879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.r T3_1.r.l T4_6.r.l T5_5.l.l ([1994353461015153618] ++ tail) = some tail from by
      intro tail
      rfl) suffix879
  | decide +kernel

theorem ok_root_1_6_5_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.r T3_1.r.l T4_6.r.l T5_5.l.r suffix879 = some suffix880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.r T3_1.r.l T4_6.r.l T5_5.l.r ([2085162491896915746] ++ tail) = some tail from by
      intro tail
      rfl) suffix880
  | decide +kernel

theorem ok_root_1_6_5_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.r T3_1.r.l T4_6.r.r T5_5.l.l suffix880 = some suffix881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.r T3_1.r.l T4_6.r.r T5_5.l.l ([2183443373361252954] ++ tail) = some tail from by
      intro tail
      rfl) suffix881
  | decide +kernel

theorem ok_root_1_6_5_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.r T3_1.r.l T4_6.r.r T5_5.l.r suffix881 = some suffix882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.r T3_1.r.l T4_6.r.r T5_5.l.r ([2336812016936986658] ++ tail) = some tail from by
      intro tail
      rfl) suffix882
  | decide +kernel

theorem ok_root_1_6_5_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.r T3_1.r.r T4_6.r.l T5_5.l.l suffix882 = some suffix883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.r T3_1.r.r T4_6.r.l T5_5.l.l ([827649414946106042] ++ tail) = some tail from by
      intro tail
      rfl) suffix883
  | decide +kernel

theorem ok_root_1_6_5_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.r T3_1.r.r T4_6.r.l T5_5.l.r suffix883 = some suffix898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.l.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.r T3_1.r.r T4_6.r.l T5_5.l.r ([0, 1435, 1435, 1435, 767, 1435, 1435, 1435, 1435, 1435, 1435, 1435, 1435, 1435, 1435] ++ tail) = some tail from by
      intro tail
      rfl) suffix898
  | decide +kernel

theorem ok_root_1_6_5_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.r T3_1.r.r T4_6.r.r T5_5.l.l suffix898 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.l.v) T1_3.l.r T2_1.l.r T3_1.r.r T4_6.r.r T5_5.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_1_6_5_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.r T3_1.r.r T4_6.r.r T5_5.l.r suffix899 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_1.r.r.v).add T4_6.r.r.v).add T5_5.l.r.v) T1_3.l.r T2_1.l.r T3_1.r.r T4_6.r.r T5_5.l.r ([953803303193417698] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_1_6_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_1.l T3_1.r T4_6.r T5_5.l suffix597 = some suffix900 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_1.l T3_1.r T4_6.r T5_5.l suffix598 = some suffix900
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix710)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix703)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_1_6_5_b6_b0
            · exact ok_root_1_6_5_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix657)
            · exact ok_root_1_6_5_b6_b2
            · exact ok_root_1_6_5_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix677)
            · exact ok_root_1_6_5_b6_b4
            · exact ok_root_1_6_5_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_1_6_5_b6_b6
            · exact ok_root_1_6_5_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix704)
            · exact ok_root_1_6_5_b6_b8
            · exact ok_root_1_6_5_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix706)
            · exact ok_root_1_6_5_b6_b10
            · exact ok_root_1_6_5_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix709)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix708)
            · exact ok_root_1_6_5_b6_b12
            · exact ok_root_1_6_5_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix709)
            · exact ok_root_1_6_5_b6_b14
            · exact ok_root_1_6_5_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix878)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix776)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix743)
            · exact ok_root_1_6_5_b6_b16
            · exact ok_root_1_6_5_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix777)
            · exact ok_root_1_6_5_b6_b18
            · exact ok_root_1_6_5_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
            · exact ok_root_1_6_5_b6_b20
            · exact ok_root_1_6_5_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
            · exact ok_root_1_6_5_b6_b22
            · exact ok_root_1_6_5_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix882)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix879)
            · exact ok_root_1_6_5_b6_b24
            · exact ok_root_1_6_5_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix881)
            · exact ok_root_1_6_5_b6_b26
            · exact ok_root_1_6_5_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix883)
            · exact ok_root_1_6_5_b6_b28
            · exact ok_root_1_6_5_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix899)
            · exact ok_root_1_6_5_b6_b30
            · exact ok_root_1_6_5_b6_b31

theorem ok_root_1_6_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_1.l T3_1.r T4_6.r T5_5.r suffix900 = some suffix1045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_1.l T3_1.r T4_6.r T5_5.r ([0, 0, 767, 767, 767, 767, 767, 767, 767, 767, 3578159602048430798, 0, 1015820931328634918, 3601951719374984722, 3575591575649153422, 998681347750728598, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 1435, 767, 767, 767, 1435, 767, 767, 2866015462245711878, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 2812394933882413062, 0, 767, 767, 767, 767, 767, 767, 1435, 767, 767, 1435, 767, 767, 1435, 1435, 767, 767, 1435, 767, 1298438688962506758, 0, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 767, 1758351173925253126, 0, 1435, 767, 1435, 767, 1435, 767, 1435, 1435, 767, 767, 1435, 3262841204587556870, 3012738826397388806, 3029042249450962950, 0, 767, 1435, 767, 1435, 1435, 1435, 5, 449348072980345454, 1479594189463834630] ++ tail) = some tail from by
      intro tail
      rfl) suffix1045
  | decide +kernel

theorem ok_root_1_6_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_1.r T3_1.l T4_6.l T5_5.l suffix1045 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_1.r T3_1.l T4_6.l T5_5.l ([3119490415944870810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_1_6_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_1.r T3_1.l T4_6.l T5_5.r suffix1046 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_1.r T3_1.l T4_6.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_1_6_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_1.r T3_1.l T4_6.r T5_5.l suffix1046 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_1.r T3_1.l T4_6.r T5_5.l ([3737446735574870874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_1_6_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_1.r T3_1.l T4_6.r T5_5.r suffix1047 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_1.r T3_1.l T4_6.r T5_5.r ([3493680611122972522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_1_6_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_1.r T3_1.r T4_6.l T5_5.l suffix1048 = some suffix1049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.l.v) T1_3.l T2_1.r T3_1.r T4_6.l T5_5.l ([1526179318688177614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1049
  | decide +kernel

theorem ok_root_1_6_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_1.r T3_1.r T4_6.l T5_5.r suffix1049 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.r.v).add T4_6.l.v).add T5_5.r.v) T1_3.l T2_1.r T3_1.r T4_6.l T5_5.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_1_6_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_1.r T3_1.r T4_6.r T5_5.l suffix1050 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.l.v) T1_3.l T2_1.r T3_1.r T4_6.r T5_5.l ([1580614674367924810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_1_6_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_1.r T3_1.r T4_6.r T5_5.r suffix1051 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_1.r.v).add T3_1.r.v).add T4_6.r.v).add T5_5.r.v) T1_3.l T2_1.r T3_1.r T4_6.r T5_5.r ([0, 2958367981058959930, 3093837996137899714, 8134779786328426, 1098032604255581954] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_1_6_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.r T2_1.l T3_1.l T4_6.l T5_5.l suffix1056 = some suffix1121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.l.v) T1_3.r T2_1.l T3_1.l T4_6.l T5_5.l ([0, 4132800333066697002, 0, 391, 391, 391, 391, 391, 391, 0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 0, 391, 4529772408156109894, 391, 391, 3373192397235658686, 391, 391, 3774012326160981974, 391, 391, 0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 3408138606715702082, 2652070430957964598, 1292529149119669970, 3012904265066429462, 0, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix1121
  | decide +kernel

theorem ok_root_1_6_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.r T2_1.l T3_1.l T4_6.l T5_5.r suffix1121 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.l.v).add T4_6.l.v).add T5_5.r.v) T1_3.r T2_1.l T3_1.l T4_6.l T5_5.r ([0, 13, 3889210129812981090, 13, 3182083415799023362, 3790447597711860638, 3362737573647222690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

theorem ok_root_1_6_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.r T2_1.l T3_1.l T4_6.r T5_5.l suffix1128 = some suffix1162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.l.v) T1_3.r T2_1.l T3_1.l T4_6.r T5_5.l ([0, 0, 17, 17, 4053235640740011542, 3963163974501145934, 17, 0, 4610428398450653602, 4609962309229156202, 4610525344318208322, 4610032866851206890, 391, 391, 767, 767, 4413285747503889702, 4610564566035298618, 4476573859818110166, 4610714374268057762, 391, 391, 4611251098664188322, 4610261754189632922, 391, 4610793599268255842, 3494790716986390682, 4350474337993630318, 4017056941448591978, 3936142780707973058, 0, 391, 391, 3972172339030708574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1162
  | decide +kernel

theorem ok_root_1_6_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.r T2_1.l T3_1.l T4_6.r T5_5.r suffix1162 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_1.l.v).add T3_1.l.v).add T4_6.r.v).add T5_5.r.v) T1_3.r T2_1.l T3_1.l T4_6.r T5_5.r ([0, 4610314162207768622, 3915898541429571590, 3880714791057907718, 4106161365240514018, 4611251262461510046, 3979907598397251590, 1, 4070519596599575610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_1_6_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.l.l T5_5.l.l suffix1172 = some suffix1192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.l.l T5_5.l.l ([0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix1192
  | decide +kernel

theorem ok_root_1_6_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.l.l T5_5.l.r suffix1192 = some suffix1217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.l.l T5_5.l.r ([0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix1217
  | decide +kernel

theorem ok_root_1_6_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.l.r T5_5.l.l suffix1217 = some suffix1248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.l.r T5_5.l.l ([0, 391, 391, 391, 391, 391, 391, 391, 391, 1823383543244000910, 391, 1895423630995213846, 391, 800750618886368574, 391, 962897780477816054, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 845813037798862062, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix1248
  | decide +kernel

theorem ok_root_1_6_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.l.r T5_5.l.r suffix1248 = some suffix1281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.l T3_1.r.l T4_6.l.r T5_5.l.r ([0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix1281
  | decide +kernel

theorem ok_root_1_6_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.l.l T5_5.l.l suffix1281 = some suffix1282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.l.l T5_5.l.l ([7330170422753786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1282
  | decide +kernel

theorem ok_root_1_6_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.l.l T5_5.l.r suffix1282 = some suffix1306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.l.l T5_5.l.r ([0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix1306
  | decide +kernel

theorem ok_root_1_6_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.l.r T5_5.l.l suffix1306 = some suffix1307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.l.r T5_5.l.l ([7611919837018474] ++ tail) = some tail from by
      intro tail
      rfl) suffix1307
  | decide +kernel

theorem ok_root_1_6_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.l.r T5_5.l.r suffix1307 = some suffix1340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.l.v).add T3_1.r.r.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.l T3_1.r.r T4_6.l.r T5_5.l.r ([0, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix1340
  | decide +kernel

theorem ok_root_1_6_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.l.l T5_5.l.l suffix1340 = some suffix1340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.l.l T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1340
  | decide +kernel

theorem ok_root_1_6_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.l.l T5_5.l.r suffix1340 = some suffix1341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.l.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.l.l T5_5.l.r ([593652722149691174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1341
  | decide +kernel

theorem ok_root_1_6_5_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.l.r T5_5.l.l suffix1341 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.l.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.l.r T5_5.l.l ([1166069078111227366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_1_6_5_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.l.r T5_5.l.r suffix1342 = some suffix1358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.r.l.v).add T2_1.l.r.v).add T3_1.r.l.v).add T4_6.l.r.v).add T5_5.l.r.v) T1_3.r.l T2_1.l.r T3_1.r.l T4_6.l.r T5_5.l.r ([0, 2328049626656362494, 391, 1435, 1435, 391, 391, 1435, 391, 391, 391, 391, 391, 391, 391, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix1358
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_01
