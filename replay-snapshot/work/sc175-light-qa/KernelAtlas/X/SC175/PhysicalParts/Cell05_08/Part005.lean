import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_08.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_7_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.l T4_7.r T5_5.r suffix5291 = some suffix5300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.l T4_7.r T5_5.r ([0, 1947422399418867110, 1938749065357434134, 2307306032721829134, 2253579247559908502, 1380347129767141014, 1362622658931334694, 1857333080788835774, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5300
  | decide +kernel

theorem ok_root_9_7_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.r T4_7.l T5_5.l suffix5300 = some suffix5300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5300
  | decide +kernel

theorem ok_root_9_7_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.r T4_7.l T5_5.r suffix5300 = some suffix5300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5300
  | decide +kernel

theorem ok_root_9_7_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.r T4_7.r T5_5.l suffix5300 = some suffix5313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.r T4_7.r T5_5.l ([0, 2579660995175056858, 2065815944348834578, 5, 2984453442615457314, 2380242231689747194, 3084046561514415046, 936726740595325706, 1052774828198600110, 5, 1390870002541796186, 1624033455631244470, 1733714375669758042] ++ tail) = some tail from by
      intro tail
      rfl) suffix5313
  | decide +kernel

theorem ok_root_9_7_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.r T4_7.r T5_5.r suffix5313 = some suffix5314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.r T4_7.r T5_5.r ([1894091550036597666] ++ tail) = some tail from by
      intro tail
      rfl) suffix5314
  | decide +kernel

theorem ok_root_9_7_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.l T4_7.l T5_5.l suffix5314 = some suffix5315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.l T4_7.l T5_5.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5315
  | decide +kernel

theorem ok_root_9_7_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.l T4_7.l T5_5.r suffix5315 = some suffix5315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.l T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5315
  | decide +kernel

theorem ok_root_9_7_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.l T4_7.r T5_5.l suffix5315 = some suffix5438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.l T4_7.r T5_5.l ([0, 5, 5, 0, 3895621111219976578, 5, 3652427052999293330, 3368700345411951546, 5, 5, 1127, 3481378078322596738, 5, 3697463032001079546, 5, 5, 3922642828996229210, 5, 5, 5, 3197563799821671462, 2873585930021641566, 1127, 5, 1127, 5, 5, 3404729262329739978, 5, 5, 5, 5, 2739137283230800990, 5, 0, 1127, 5, 1127, 5, 1127, 5, 459, 1127, 5, 5, 5, 5, 5, 1127, 5, 459, 1127, 459, 459, 1127, 5, 459, 5, 5, 459, 5, 5, 5, 5, 5, 5, 5, 0, 895, 5, 571, 571, 1127, 5, 459, 1127, 895, 5, 5, 5, 5, 5, 895, 5, 571, 571, 895, 571, 571, 895, 895, 5, 895, 895, 5, 5, 5, 0, 459, 1127, 459, 1127, 459, 459, 1127, 5, 459, 5, 459, 5, 1127, 459, 1127, 459, 459, 1127, 459, 5, 459, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5438
  | decide +kernel

theorem ok_root_9_7_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.l T4_7.r T5_5.r suffix5438 = some suffix5439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.l T4_7.r T5_5.r ([2406710843031952274] ++ tail) = some tail from by
      intro tail
      rfl) suffix5439
  | decide +kernel

theorem ok_root_9_7_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.r T4_7.l T5_5.l suffix5439 = some suffix5439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5439
  | decide +kernel

theorem ok_root_9_7_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.r T4_7.l T5_5.r suffix5439 = some suffix5439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5439
  | decide +kernel

theorem ok_root_9_7_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.r T4_7.r T5_5.l suffix5439 = some suffix5462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.r T4_7.r T5_5.l ([0, 3307816535141127906, 5, 5, 5, 0, 459, 459, 1127, 459, 1127, 459, 459, 459, 459, 1127, 459, 5, 459, 459, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5462
  | decide +kernel

theorem ok_root_9_7_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.r T4_7.r T5_5.r suffix5462 = some suffix5463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.r T4_7.r T5_5.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5463
  | decide +kernel

theorem ok_root_9_7_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.l T4_7.l T5_5.l suffix5463 = some suffix5464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.l T4_7.l T5_5.l ([2326902353610939462] ++ tail) = some tail from by
      intro tail
      rfl) suffix5464
  | decide +kernel

theorem ok_root_9_7_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.l T4_7.l T5_5.r suffix5464 = some suffix5464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.l T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5464
  | decide +kernel

theorem ok_root_9_7_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.l T4_7.r T5_5.l suffix5464 = some suffix5508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.l T4_7.r T5_5.l ([0, 656304601242279934, 7760630321430518, 430676929201528830, 8221755634810622, 268960304073867262, 5, 5, 0, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 895, 571, 571, 1024694923737177934, 5, 215106318925570006, 971003219960405686, 7769434836967206, 88684969484402686, 7993572394024814] ++ tail) = some tail from by
      intro tail
      rfl) suffix5508
  | decide +kernel

theorem ok_root_9_7_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.l T4_7.r T5_5.r suffix5508 = some suffix5509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.l T4_7.r T5_5.r ([1326717479350705486] ++ tail) = some tail from by
      intro tail
      rfl) suffix5509
  | decide +kernel

theorem ok_root_9_7_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.r T4_7.l T5_5.l suffix5509 = some suffix5509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5509
  | decide +kernel

theorem ok_root_9_7_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.r T4_7.l T5_5.r suffix5509 = some suffix5509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5509
  | decide +kernel

theorem ok_root_9_7_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.r T4_7.r T5_5.l suffix5509 = some suffix5513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.r T4_7.r T5_5.l ([0, 8819018597907950, 170738001603731110, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5513
  | decide +kernel

theorem ok_root_9_7_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.r T4_7.r T5_5.r suffix5513 = some suffix5513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.r T4_7.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5513
  | decide +kernel

theorem ok_root_9_7_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.l T4_7.l T5_5.l suffix5513 = some suffix5514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.l T4_7.l T5_5.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5514
  | decide +kernel

theorem ok_root_9_7_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.l T4_7.l T5_5.r suffix5514 = some suffix5514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.l T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5514
  | decide +kernel

theorem ok_root_9_7_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.l T4_7.r T5_5.l suffix5514 = some suffix5557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.l T4_7.r T5_5.l ([0, 5, 0, 895, 571, 571, 895, 571, 571, 895, 895, 895, 895, 571, 571, 895, 895, 571, 895, 5, 5, 0, 5, 459, 5, 5, 459, 1127, 459, 459, 5, 5, 5, 5, 5, 895, 459, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5557
  | decide +kernel

theorem ok_root_9_7_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.l T4_7.r T5_5.r suffix5557 = some suffix5558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.l T4_7.r T5_5.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5558
  | decide +kernel

theorem ok_root_9_7_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.r T4_7.l T5_5.l suffix5558 = some suffix5558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5558
  | decide +kernel

theorem ok_root_9_7_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.r T4_7.l T5_5.r suffix5558 = some suffix5558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5558
  | decide +kernel

theorem ok_root_9_7_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.r T4_7.r T5_5.l suffix5558 = some suffix5565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.r T4_7.r T5_5.l ([0, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5565
  | decide +kernel

theorem ok_root_9_7_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.r T4_7.r T5_5.r suffix5565 = some suffix5566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.r T4_7.r T5_5.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5566
  | decide +kernel

theorem ok_root_9_7_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_9.v).add T4_7.v).add T5_5.v) T1_5 T2_8 T3_9 T4_7 T5_5 suffix4971 = some suffix5566 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_8 T3_9 T4_7 T5_5 suffix4972 = some suffix5566
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5463)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5300)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4973)
            · exact ok_root_9_7_5_b0
            · exact ok_root_9_7_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5291)
            · exact ok_root_9_7_5_b2
            · exact ok_root_9_7_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5300)
            · exact ok_root_9_7_5_b4
            · exact ok_root_9_7_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
            · exact ok_root_9_7_5_b6
            · exact ok_root_9_7_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5439)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
            · exact ok_root_9_7_5_b8
            · exact ok_root_9_7_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5438)
            · exact ok_root_9_7_5_b10
            · exact ok_root_9_7_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5439)
            · exact ok_root_9_7_5_b12
            · exact ok_root_9_7_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5462)
            · exact ok_root_9_7_5_b14
            · exact ok_root_9_7_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5513)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
            · exact ok_root_9_7_5_b16
            · exact ok_root_9_7_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5508)
            · exact ok_root_9_7_5_b18
            · exact ok_root_9_7_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5509)
            · exact ok_root_9_7_5_b20
            · exact ok_root_9_7_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5513)
            · exact ok_root_9_7_5_b22
            · exact ok_root_9_7_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5558)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5514)
            · exact ok_root_9_7_5_b24
            · exact ok_root_9_7_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5557)
            · exact ok_root_9_7_5_b26
            · exact ok_root_9_7_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5558)
            · exact ok_root_9_7_5_b28
            · exact ok_root_9_7_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5565)
            · exact ok_root_9_7_5_b30
            · exact ok_root_9_7_5_b31

theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix5566 = some suffix5567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5567
  | decide +kernel

theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix5567 = some suffix5567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5567
  | decide +kernel

theorem ok_root_9_7_8 : run_root_9_7 T5_8 suffix5567 = some suffix5567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5567
  | decide +kernel

theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix5567 = some suffix5567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5567
  | decide +kernel

theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix5567 = some suffix5567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5567
  | decide +kernel

theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix5567 = some suffix5567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5567
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix3139 = some suffix5567 := by
  have h12 : allH [] run_root_9_7 suffix5567 = some suffix5567 := rfl
  have h11 := prepend (f := run_root_9_7) ok_root_9_7_11 h12
  have h10 := prepend (f := run_root_9_7) ok_root_9_7_10 h11
  have h9 := prepend (f := run_root_9_7) ok_root_9_7_9 h10
  have h8 := prepend (f := run_root_9_7) ok_root_9_7_8 h9
  have h7 := prepend (f := run_root_9_7) ok_root_9_7_7 h8
  have h6 := prepend (f := run_root_9_7) ok_root_9_7_6 h7
  have h5 := prepend (f := run_root_9_7) ok_root_9_7_5 h6
  have h4 := prepend (f := run_root_9_7) ok_root_9_7_4 h5
  have h3 := prepend (f := run_root_9_7) ok_root_9_7_3 h4
  have h2 := prepend (f := run_root_9_7) ok_root_9_7_2 h3
  have h1 := prepend (f := run_root_9_7) ok_root_9_7_1 h2
  have h0 := prepend (f := run_root_9_7) ok_root_9_7_0 h1
  exact h0

noncomputable def run_root_9_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_9.v).add T4_8.v).add v.v) T1_5 T2_8 T3_9 T4_8 v

theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix5567 = some suffix5567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5567
  | decide +kernel

theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix5567 = some suffix5567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5567
  | decide +kernel

theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix5567 = some suffix5567 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5567
  | decide +kernel

theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix5567 = some suffix5568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_8 T5_3 ([3147443096638980102] ++ tail) = some tail from by
      intro tail
      rfl) suffix5568
  | decide +kernel

theorem ok_root_9_8_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.l T4_8.l T5_4.l suffix5569 = some suffix5570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.l T4_8.l T5_4.l ([2813947519098785798] ++ tail) = some tail from by
      intro tail
      rfl) suffix5570
  | decide +kernel

theorem ok_root_9_8_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.l suffix5571 = some suffix5604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.l ([0, 459, 571, 2768211984515068238, 1127, 459, 459, 1127, 1127, 459, 459, 459, 1127, 459, 459, 459, 459, 459, 571, 1966905759623017382, 571, 459, 459, 1127, 1127, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix5604
  | decide +kernel

theorem ok_root_9_8_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.r suffix5604 = some suffix5637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.r ([0, 571, 367, 571, 571, 1127, 571, 1127, 431, 571, 571, 571, 431, 459, 431, 431, 431, 571, 571, 571, 571, 571, 571, 571, 571, 459, 571, 571, 571, 459, 571, 459, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix5637
  | decide +kernel

theorem ok_root_9_8_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.l suffix5637 = some suffix5638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.l ([2020747048663200686] ++ tail) = some tail from by
      intro tail
      rfl) suffix5638
  | decide +kernel

theorem ok_root_9_8_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.r suffix5638 = some suffix5671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.r ([0, 1903363247411328266, 431, 1867211425348933106, 1515807753924564954, 431, 431, 1939664499975893998, 431, 2317131802478253298, 431, 2182032644109727202, 431, 431, 431, 431, 431, 571, 571, 1173877070958434450, 754998535600990842, 1127, 1127, 1088651485148354434, 530222938288511434, 571, 571, 1461764592755710074, 1087834157166209658, 1127, 431, 1417018682868373346, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix5671
  | decide +kernel

theorem ok_root_9_8_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.l suffix5671 = some suffix5704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.l ([0, 459, 459, 1127, 1127, 459, 459, 1, 1127, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 1127, 459, 459, 2723953167787053062, 1127, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix5704
  | decide +kernel

theorem ok_root_9_8_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.r suffix5704 = some suffix5737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.r ([0, 1127, 431, 431, 431, 1127, 1127, 1127, 431, 459, 431, 431, 431, 459, 431, 431, 431, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 1127, 459, 459, 459, 431, 459, 459, 459, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix5737
  | decide +kernel

theorem ok_root_9_8_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.l suffix5737 = some suffix5738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.l ([2363507962447654982] ++ tail) = some tail from by
      intro tail
      rfl) suffix5738
  | decide +kernel

theorem ok_root_9_8_4_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.r suffix5738 = some suffix5771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.r ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 1127, 431, 1017099271322629586, 431, 1127, 431, 1265078082046260258, 431, 1127, 431, 1408424582158464434, 431, 1127, 431, 1561964200077554606, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix5771
  | decide +kernel

theorem ok_root_9_8_4_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.l suffix5771 = some suffix5804 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix5804
  | decide +kernel

theorem ok_root_9_8_4_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.r suffix5804 = some suffix5837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.r ([0, 459, 571, 1127, 571, 459, 459, 459, 431, 459, 1127, 459, 3386865245982435122, 459, 459, 459, 431, 459, 571, 459, 571, 459, 459, 459, 459, 459, 459, 459, 571, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix5837
  | decide +kernel

theorem ok_root_9_8_4_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.l suffix5837 = some suffix5838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.l ([2614589263030424350] ++ tail) = some tail from by
      intro tail
      rfl) suffix5838
  | decide +kernel

theorem ok_root_9_8_4_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.r suffix5838 = some suffix5871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.r ([0, 2730882769654125778, 431, 2487837871817749978, 431, 431, 431, 431, 431, 3144620542690497698, 2900942678712297402, 13, 13, 459, 431, 2991959675365839822, 431, 1767613775159097362, 571, 1740627327407175770, 1416139790825007738, 459, 431, 1731857476635350858, 431, 2145441412532975578, 1838774863626980026, 13, 1757947427272927858, 459, 459, 2046696274697320234, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix5871
  | decide +kernel

theorem ok_root_9_8_4_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.l suffix5871 = some suffix5904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix5904
  | decide +kernel

theorem ok_root_9_8_4_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.r suffix5904 = some suffix5937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.r ([0, 459, 431, 431, 431, 459, 431, 431, 431, 459, 459, 459, 431, 459, 459, 459, 431, 459, 459, 459, 431, 459, 459, 459, 431, 459, 459, 459, 459, 459, 459, 459, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix5937
  | decide +kernel

theorem ok_root_9_8_4_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.l suffix5937 = some suffix5938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.l ([2840278718410944518] ++ tail) = some tail from by
      intro tail
      rfl) suffix5938
  | decide +kernel

theorem ok_root_9_8_4_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.r suffix5938 = some suffix5971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.r ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 459, 431, 1768229085059298722, 431, 459, 431, 431, 431, 459, 431, 459, 431, 459, 431, 459, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix5971
  | decide +kernel

theorem ok_root_9_8_4_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.l suffix5971 = some suffix6002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.l ([0, 571, 571, 9, 571, 459, 459, 1282916910513517762, 1127, 459, 459, 459, 571, 459, 459, 459, 459, 9, 571, 571, 17, 571, 8512891719580130, 459, 571, 9, 571, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix6002
  | decide +kernel

theorem ok_root_9_8_4_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.r suffix6002 = some suffix6035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.r ([0, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 459, 571, 459, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 459, 571, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix6035
  | decide +kernel

theorem ok_root_9_8_4_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.l suffix6035 = some suffix6036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.l ([800518029228333250] ++ tail) = some tail from by
      intro tail
      rfl) suffix6036
  | decide +kernel

theorem ok_root_9_8_4_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.r suffix6036 = some suffix6037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.r ([7840793753193474] ++ tail) = some tail from by
      intro tail
      rfl) suffix6037
  | decide +kernel

theorem ok_root_9_8_4_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.l suffix6037 = some suffix6038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.l ([1134904306734650378] ++ tail) = some tail from by
      intro tail
      rfl) suffix6038
  | decide +kernel

theorem ok_root_9_8_4_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.r suffix6038 = some suffix6071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.r ([0, 1127, 571, 1127, 571, 1127, 1127, 1127, 1127, 459, 459, 459, 571, 459, 459, 459, 459, 1127, 571, 1127, 571, 1127, 1127, 1127, 1127, 459, 571, 459, 571, 459, 459, 459, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix6071
  | decide +kernel

theorem ok_root_9_8_4_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.l suffix6071 = some suffix6072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.l ([441060920462628458] ++ tail) = some tail from by
      intro tail
      rfl) suffix6072
  | decide +kernel

theorem ok_root_9_8_4_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.r suffix6072 = some suffix6104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.r ([0, 1127, 1127, 215511589086239050, 8161297299303218, 1127, 1127, 8926093142448130, 8486306341456442, 1127, 1127, 566414359949269274, 7959394896423842, 459, 1127, 395796182820599754, 8310770759592594, 8292964043213546, 8064257436855326, 8152552653679394, 7967774972898326, 17, 1127, 21, 8205269174479634, 571, 8047265582140242, 7840489162665078, 1127, 1127, 8293229979040386, 8038100826090466] ++ tail) = some tail from by
      intro tail
      rfl) suffix6104
  | decide +kernel

theorem ok_root_9_8_4_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.l suffix6104 = some suffix6135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix6135
  | decide +kernel

theorem ok_root_9_8_4_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.r suffix6135 = some suffix6168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.r ([0, 459, 571, 459, 571, 459, 459, 459, 459, 459, 459, 459, 571, 459, 459, 459, 459, 459, 571, 571, 571, 459, 459, 459, 459, 459, 571, 459, 571, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix6168
  | decide +kernel

theorem ok_root_9_8_4_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.l suffix6168 = some suffix6169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.l ([1363045963458000898] ++ tail) = some tail from by
      intro tail
      rfl) suffix6169
  | decide +kernel

theorem ok_root_9_8_4_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.r suffix6169 = some suffix6202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.r ([0, 571, 571, 9, 571, 459, 571, 1016093033498675650, 502595032875396142, 1353291577332402730, 571, 9, 1051383534228843566, 459, 459, 1299476942783695250, 835439424763857950, 571, 571, 9, 571, 459, 571, 403849800550517658, 571, 571, 571, 9, 571, 459, 459, 9, 160312828310711750] ++ tail) = some tail from by
      intro tail
      rfl) suffix6202
  | decide +kernel

theorem ok_root_9_8_4_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.l suffix6202 = some suffix6235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.l ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix6235
  | decide +kernel

theorem ok_root_9_8_4_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.r suffix6235 = some suffix6268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.r ([0, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix6268
  | decide +kernel

theorem ok_root_9_8_4_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.l suffix6268 = some suffix6269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.l ([1161047883386434962] ++ tail) = some tail from by
      intro tail
      rfl) suffix6269
  | decide +kernel

theorem ok_root_9_8_4_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.r suffix6269 = some suffix6302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.r ([0, 459, 459, 899307134644312306, 223741145856592866, 459, 459, 459, 431, 459, 459, 459, 459, 459, 459, 459, 431, 459, 459, 196965572409215818, 7664863470341366, 459, 459, 459, 7884469678058574, 459, 459, 459, 459, 459, 459, 459, 459] ++ tail) = some tail from by
      intro tail
      rfl) suffix6302
  | decide +kernel

theorem ok_root_9_8_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.l T4_8.l T5_4.r suffix5570 = some suffix6302 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_9.l T4_8.l T5_4.r suffix5571 = some suffix6302
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5971)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5771)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5604)
            · exact ok_root_9_8_4_b1_b0
            · exact ok_root_9_8_4_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5638)
            · exact ok_root_9_8_4_b1_b2
            · exact ok_root_9_8_4_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5704)
            · exact ok_root_9_8_4_b1_b4
            · exact ok_root_9_8_4_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5738)
            · exact ok_root_9_8_4_b1_b6
            · exact ok_root_9_8_4_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5871)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5804)
            · exact ok_root_9_8_4_b1_b8
            · exact ok_root_9_8_4_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
            · exact ok_root_9_8_4_b1_b10
            · exact ok_root_9_8_4_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5904)
            · exact ok_root_9_8_4_b1_b12
            · exact ok_root_9_8_4_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5938)
            · exact ok_root_9_8_4_b1_b14
            · exact ok_root_9_8_4_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6037)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6002)
            · exact ok_root_9_8_4_b1_b16
            · exact ok_root_9_8_4_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6036)
            · exact ok_root_9_8_4_b1_b18
            · exact ok_root_9_8_4_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6038)
            · exact ok_root_9_8_4_b1_b20
            · exact ok_root_9_8_4_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
            · exact ok_root_9_8_4_b1_b22
            · exact ok_root_9_8_4_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6202)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6135)
            · exact ok_root_9_8_4_b1_b24
            · exact ok_root_9_8_4_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6169)
            · exact ok_root_9_8_4_b1_b26
            · exact ok_root_9_8_4_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6235)
            · exact ok_root_9_8_4_b1_b28
            · exact ok_root_9_8_4_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6269)
            · exact ok_root_9_8_4_b1_b30
            · exact ok_root_9_8_4_b1_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_08
