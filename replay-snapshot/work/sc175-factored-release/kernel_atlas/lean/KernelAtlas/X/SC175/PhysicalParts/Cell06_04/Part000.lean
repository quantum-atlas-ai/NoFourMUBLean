import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell06_04
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_4.v).add v.v) T1_6 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2192562532099320370, 2562544441554377042, 2408658112383817946, 3255044588305389402, 2750756062633138178] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2885810613588597170, 2462358457651567090, 2840621398483802226, 0, 0, 0, 0, 1471716520290687410, 2101978644522997562, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_4.v).add T3_2.v).add v.v) T1_6 T2_4 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix16 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 5, 0, 5, 5, 5, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_2.v).add T4_3.v).add v.v) T1_6 T2_4 T3_2 T4_3 v

theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_2_3_2 : run_root_2_3 T5_2 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_2_3_3 : run_root_2_3 T5_3 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix24 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_5 ([0, 1152040008178211878, 1327394709299010806, 359503067256807422] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_2_3_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_2.l T4_3.l T5_6.l suffix29 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_2.l T4_3.l T5_6.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_2_3_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_2.l T4_3.l T5_6.r suffix30 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_2.l T4_3.l T5_6.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2_3_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_2.l T4_3.r T5_6.l suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_2.l T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2_3_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_2.l T4_3.r T5_6.r suffix31 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_2.l T4_3.r T5_6.r ([1894091550036597666] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_2_3_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_2.r T4_3.l T5_6.l suffix32 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_2.r T4_3.l T5_6.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_2_3_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_2.r T4_3.l T5_6.r suffix33 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_2.r T4_3.l T5_6.r ([2406710843031952274] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_2_3_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_2.r T4_3.r T5_6.l suffix34 = some suffix35 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_2.r T4_3.r T5_6.l ([1326717479350705486] ++ tail) = some tail from by
      intro tail
      rfl) suffix35
  | decide +kernel

theorem ok_root_2_3_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_2.r T4_3.r T5_6.r suffix35 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_2.r T4_3.r T5_6.r ([0, 5, 2253579247559908502, 1362622658931334694, 1938749065357434134, 1857333080788835774, 2307306032721829134, 1380347129767141014, 1947422399418867110] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_3_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_2.l T4_3.l T5_6.l suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_2.l T4_3.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_3_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_2.l T4_3.l T5_6.r suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_2.l T4_3.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_3_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_2.l T4_3.r T5_6.l suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_2.l T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_3_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_2.l T4_3.r T5_6.r suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_2.l T4_3.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_3_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_2.r T4_3.l T5_6.l suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_2.r T4_3.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_3_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_2.r T4_3.l T5_6.r suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_2.r T4_3.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_3_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_2.r T4_3.r T5_6.l suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_2.r T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_3_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_2.r T4_3.r T5_6.r suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_2.r T4_3.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_3_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_2.l T4_3.l T5_6.l suffix44 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_2.l T4_3.l T5_6.l ([0, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_2_3_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_2.l T4_3.l T5_6.r suffix51 = some suffix74 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_2.l T4_3.l T5_6.r ([0, 5, 5, 5, 5, 5, 5, 0, 5, 219, 219, 219, 267, 5, 267, 219, 267, 267, 219, 219, 267, 267, 3307816535141127906] ++ tail) = some tail from by
      intro tail
      rfl) suffix74
  | decide +kernel

theorem ok_root_2_3_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_2.l T4_3.r T5_6.l suffix74 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_2.l T4_3.r T5_6.l ([0, 5, 170738001603731110, 8819018597907950] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_2_3_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_2.l T4_3.r T5_6.r suffix78 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_2.l T4_3.r T5_6.r ([0, 1624033455631244470, 2380242231689747194, 1052774828198600110, 2065815944348834578, 1733714375669758042, 3084046561514415046, 1390870002541796186, 2984453442615457314, 936726740595325706, 2579660995175056858, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_2_3_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_2.r T4_3.l T5_6.l suffix91 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_2.r T4_3.l T5_6.l ([0, 5, 5, 5, 5, 5, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 5, 5, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 147, 267, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_2_3_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_2.r T4_3.l T5_6.r suffix134 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_2.r T4_3.l T5_6.r ([0, 5, 5, 5, 5, 5, 5, 2739137283230800990, 5, 5, 5, 0, 267, 219, 219, 267, 267, 267, 219, 267, 267, 267, 219, 219, 267, 267, 219, 219, 267, 267, 267, 267, 267, 0, 5, 5, 219, 219, 267, 5, 219, 219, 5, 5, 5, 219, 5, 219, 219, 267, 5, 219, 219, 267, 219, 219, 267, 5, 219, 219, 5, 5, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 219, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 0, 267, 5, 219, 219, 5, 5, 751, 751, 5, 5, 751, 751, 267, 3922642828996229210, 219, 219, 267, 3697463032001079546, 267, 751, 267, 5, 267, 5, 267, 5, 267, 751, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_2_3_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_2.r T4_3.r T5_6.l suffix257 = some suffix301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_2.r T4_3.r T5_6.l ([0, 971003219960405686, 268960304073867262, 1024694923737177934, 430676929201528830, 5, 7993572394024814, 215106318925570006, 8221755634810622, 88684969484402686, 0, 267, 267, 277572125291175934, 267, 267, 267, 147, 628404604593692670, 267, 5, 267, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 7769434836967206, 7760630321430518, 5, 5, 656304601242279934] ++ tail) = some tail from by
      intro tail
      rfl) suffix301
  | decide +kernel

theorem ok_root_2_3_6_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.l suffix302 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.l ([1632627702106168694] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2_3_6_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.r suffix303 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.r ([2343721420061678598] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_2_3_6_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.l suffix304 = some suffix305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.l ([1025230618369203862] ++ tail) = some tail from by
      intro tail
      rfl) suffix305
  | decide +kernel

theorem ok_root_2_3_6_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.r suffix305 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.r ([1921015695475219606] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_2_3_6_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.l suffix306 = some suffix307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.l ([1695273862930898470] ++ tail) = some tail from by
      intro tail
      rfl) suffix307
  | decide +kernel

theorem ok_root_2_3_6_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.r suffix307 = some suffix308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.r ([2379275665888255206] ++ tail) = some tail from by
      intro tail
      rfl) suffix308
  | decide +kernel

theorem ok_root_2_3_6_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.l suffix308 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.l ([1033789783467368286] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_2_3_6_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.r suffix309 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.r ([0, 751, 2190423162309582166, 1434460307727589038, 1911577916865519022, 751, 751, 751, 751, 5, 2343606933413436646, 1713674491093065214, 2109771295964011814, 751, 751, 1686433317232057950, 2073505356419440022, 219, 219, 219, 219, 751, 219, 751, 751, 751, 219, 1632758999587757582, 2172918164520705238, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_2_3_6_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.l suffix342 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_2_3_6_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.r suffix343 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_2_3_6_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.l suffix344 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_2_3_6_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.r suffix344 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.r ([2371410447564807146] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_2_3_6_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.l suffix345 = some suffix346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix346
  | decide +kernel

theorem ok_root_2_3_6_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.r suffix346 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_2_3_6_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.l suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.l ([1686767302546038262] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_2_3_6_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.r suffix348 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.r ([2298860959143304398] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_2_3_6_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.l suffix349 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 267, 219, 5, 219, 267, 219, 5, 219, 219, 219, 219, 219, 219, 219, 219, 219, 267, 219, 219, 219, 267, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_2_3_6_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.r suffix382 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_2_3_6_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.l suffix415 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 5, 219, 219, 827318061697605470, 219, 323437858750832638, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 8801057296105278, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_2_3_6_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.r suffix446 = some suffix479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix479
  | decide +kernel

theorem ok_root_2_3_6_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.l suffix479 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.l ([0, 267, 219, 219, 219, 267, 267, 751, 219, 267, 267, 5, 219, 267, 267, 751, 751, 219, 219, 219, 219, 267, 219, 147, 219, 267, 219, 147, 219, 147, 267, 147, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_2_3_6_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.r suffix512 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 751, 751, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_2_3_6_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.l suffix545 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.l ([0, 219, 219, 151822724346994686, 219, 751, 219, 751, 219, 826949149495664598, 219, 449068709768806398, 219, 751, 751, 556786145636433918, 751, 219, 219, 219, 219, 147, 219, 751, 219, 147, 219, 26262139023359998, 219, 147, 147, 147, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_2_3_6_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.r suffix578 = some suffix611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix611
  | decide +kernel

theorem ok_root_2_3_6_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.l suffix611 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.l ([2191556759242415018] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_2_3_6_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.r suffix612 = some suffix613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.r ([3226883056178567434] ++ tail) = some tail from by
      intro tail
      rfl) suffix613
  | decide +kernel

theorem ok_root_2_3_6_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.l suffix613 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.l ([1606980550696901830] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_2_3_6_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.r suffix614 = some suffix615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.r ([2858431259540437170] ++ tail) = some tail from by
      intro tail
      rfl) suffix615
  | decide +kernel

theorem ok_root_2_3_6_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.l suffix615 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.l ([2190915399946607806] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_2_3_6_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.r suffix616 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.r ([3072987591344134874] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_2_3_6_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.l suffix617 = some suffix618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.l ([1534084144571620894] ++ tail) = some tail from by
      intro tail
      rfl) suffix618
  | decide +kernel

theorem ok_root_2_3_6_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.r suffix618 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.r ([2659429614538988434] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_2_3_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_2.r T4_3.r T5_6.r suffix301 = some suffix619 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_4.l T3_2.r T4_3.r T5_6.r suffix302 = some suffix619
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix349)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix303)
            · exact ok_root_2_3_6_b23_b0
            · exact ok_root_2_3_6_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
            · exact ok_root_2_3_6_b23_b2
            · exact ok_root_2_3_6_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix307)
            · exact ok_root_2_3_6_b23_b4
            · exact ok_root_2_3_6_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix309)
            · exact ok_root_2_3_6_b23_b6
            · exact ok_root_2_3_6_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix345)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
            · exact ok_root_2_3_6_b23_b8
            · exact ok_root_2_3_6_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
            · exact ok_root_2_3_6_b23_b10
            · exact ok_root_2_3_6_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_2_3_6_b23_b12
            · exact ok_root_2_3_6_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_2_3_6_b23_b14
            · exact ok_root_2_3_6_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix382)
            · exact ok_root_2_3_6_b23_b16
            · exact ok_root_2_3_6_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix446)
            · exact ok_root_2_3_6_b23_b18
            · exact ok_root_2_3_6_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
            · exact ok_root_2_3_6_b23_b20
            · exact ok_root_2_3_6_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
            · exact ok_root_2_3_6_b23_b22
            · exact ok_root_2_3_6_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix612)
            · exact ok_root_2_3_6_b23_b24
            · exact ok_root_2_3_6_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix614)
            · exact ok_root_2_3_6_b23_b26
            · exact ok_root_2_3_6_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix616)
            · exact ok_root_2_3_6_b23_b28
            · exact ok_root_2_3_6_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix618)
            · exact ok_root_2_3_6_b23_b30
            · exact ok_root_2_3_6_b23_b31

theorem ok_root_2_3_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_2.l T4_3.l T5_6.l suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_2.l T4_3.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_2_3_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_2.l T4_3.l T5_6.r suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_2.l T4_3.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_2_3_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_2.l T4_3.r T5_6.l suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_2.l T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_2_3_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_2.l T4_3.r T5_6.r suffix619 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_2.l T4_3.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_2_3_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_2.r T4_3.l T5_6.l suffix619 = some suffix620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_2.r T4_3.l T5_6.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix620
  | decide +kernel

theorem ok_root_2_3_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_2.r T4_3.l T5_6.r suffix620 = some suffix621 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_2.r T4_3.l T5_6.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix621
  | decide +kernel

theorem ok_root_2_3_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_2.r T4_3.r T5_6.l suffix621 = some suffix622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_2.r T4_3.r T5_6.l ([2326902353610939462] ++ tail) = some tail from by
      intro tail
      rfl) suffix622
  | decide +kernel

theorem ok_root_2_3_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_2.r T4_3.r T5_6.r suffix622 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_2.r T4_3.r T5_6.r ([2884926435082902290] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root_2_3_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_2.v).add T4_3.v).add T5_6.v) T1_6 T2_4 T3_2 T4_3 T5_6 suffix28 = some suffix623 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_4 T3_2 T4_3 T5_6 suffix29 = some suffix623
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix32)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix31)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix30)
            · exact ok_root_2_3_6_b0
            · exact ok_root_2_3_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix31)
            · exact ok_root_2_3_6_b2
            · exact ok_root_2_3_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix34)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix33)
            · exact ok_root_2_3_6_b4
            · exact ok_root_2_3_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix35)
            · exact ok_root_2_3_6_b6
            · exact ok_root_2_3_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_3_6_b8
            · exact ok_root_2_3_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_3_6_b10
            · exact ok_root_2_3_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_3_6_b12
            · exact ok_root_2_3_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_3_6_b14
            · exact ok_root_2_3_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix91)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix74)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix51)
            · exact ok_root_2_3_6_b16
            · exact ok_root_2_3_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix78)
            · exact ok_root_2_3_6_b18
            · exact ok_root_2_3_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
            · exact ok_root_2_3_6_b20
            · exact ok_root_2_3_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix301)
            · exact ok_root_2_3_6_b22
            · exact ok_root_2_3_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_2_3_6_b24
            · exact ok_root_2_3_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_2_3_6_b26
            · exact ok_root_2_3_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix620)
            · exact ok_root_2_3_6_b28
            · exact ok_root_2_3_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
            · exact ok_root_2_3_6_b30
            · exact ok_root_2_3_6_b31

theorem ok_root_2_3_7 : run_root_2_3 T5_7 suffix623 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_7 ([0, 2659219452838550066, 2802337297477933922, 0, 2712550611273915338, 2559858682997251034, 2757230649118039142, 2523425729295686822, 3198380716329016178, 0, 4428509069158617718, 0, 3343502155708373090, 3182198289588729602, 4159224347801051502, 3601419558623175182, 4024344773277556742, 0, 5, 3314964854472711018, 4607427029892257090, 4003707691272271906, 5, 0, 3144763985383922234, 4256260264711690098, 3064366690675464650, 4059134262430643618, 3108212353078926218, 3868599470874859930, 0, 2631476833010326630, 3117509334012009306, 2424689130106526854, 3000797961622919986, 751, 3036216185671654402, 2361384052100963622, 2883440934895229954, 2712646999106133022, 2541861713523776566, 9, 2667400205661379734, 3045399117875387346, 2469567011294813374, 2910620673422400458, 219, 3662154412056386018, 219, 3581594758792878442, 751, 751, 751, 751, 2973776389561391970, 3590360460332898802, 2785082121222364010, 3518772856269838730, 751, 751, 751, 3297758494517631682, 4229080191260956834, 3217682252724967914, 3144575023751109442, 2991922643508140906, 3905453967261309290, 0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 4608243992526201206, 0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 4474045355723530246, 0, 219, 219, 219, 219, 219, 751, 219, 219, 219, 4373002165552453634, 219, 219, 751, 4003707347842595066, 219, 751, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 751, 219, 219, 4607242173938885714, 0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 4608068019025535606, 4149540373368698234, 3862188567137772698, 4609363867047125230, 4202524657376565314, 4607531990119093602, 3951258767152494482, 4608335789155345374, 4607663682482905454, 3915520391157651674] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_04
