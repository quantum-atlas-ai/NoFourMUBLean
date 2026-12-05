import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_04.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_0_2 : run_root_8_0 T5_2 suffix687 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_2 ([0, 3466610714692944470] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_8_0_3 : run_root_8_0 T5_3 suffix689 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_8_0_4 : run_root_8_0 T5_4 suffix689 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_8_0_5 : run_root_8_0 T5_5 suffix689 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_8_0_6 : run_root_8_0 T5_6 suffix689 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_8_0_7 : run_root_8_0 T5_7 suffix689 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_8_0_8 : run_root_8_0 T5_8 suffix689 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_8_0_9 : run_root_8_0 T5_9 suffix689 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_8_0_10 : run_root_8_0 T5_10 suffix689 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_8_0_11 : run_root_8_0 T5_11 suffix689 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_8_0 : run_root_8 T4_0 suffix146 = some suffix690 := by
  have h12 : allH [] run_root_8_0 suffix690 = some suffix690 := rfl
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

theorem ok_root_8_1 : run_root_8 T4_1 suffix690 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix692 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix692 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix692 = some suffix694 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([4330874869186040222, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix694
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix694 = some suffix711 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 0, 3628646576510968994, 4610177141123445294, 4024269728092750766, 3781786616156587522, 0, 2795366416497108978, 9, 2858601868535858954, 2498449486169065850, 9, 4250605888769242210, 3110821340502074906, 0, 2560713227627546794, 1624343518818371610] ++ tail) = some tail from by
      intro tail
      rfl) suffix711
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix711 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 0, 3317897704006158266, 9, 2822484522176481386, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix717 = some suffix720 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([2633661988726625230, 0, 2543286840206792474] ++ tail) = some tail from by
      intro tail
      rfl) suffix720
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix720 = some suffix722 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([1588755171993712546, 1125043315159332906] ++ tail) = some tail from by
      intro tail
      rfl) suffix722
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix722 = some suffix724 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([1164884197923609378, 34744574119050326] ++ tail) = some tail from by
      intro tail
      rfl) suffix724
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix724 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([0, 0, 5, 1984574514695722370, 529799094810442258, 1061736812948011346, 5, 13, 1443088049796806826, 1921233848968075370, 241427135695158350, 1255061743738075826, 0, 2287836281783663966, 0, 5, 763327753071098442] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

noncomputable def run_root_8_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_8.v).add T4_11.v).add v.v) T1_9 T2_4 T3_8 T4_11 v

theorem ok_root_8_11_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_8.l T4_11.l T5_0.l suffix742 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_8.l T4_11.l T5_0.l ([0, 5, 17, 5, 5, 17, 0, 5, 975, 663, 663, 663, 663, 5, 663, 663, 5, 5, 5, 2143719373817031134] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_8_11_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_8.l T4_11.l T5_0.r suffix762 = some suffix834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_8.l T4_11.l T5_0.r ([0, 5, 3708003590241464326, 3726729506701918214, 1820954870836885226, 2660505885250613942, 0, 975, 975, 975, 975, 975, 975, 975, 975, 5, 5, 5, 5, 975, 975, 975, 975, 975, 975, 663, 975, 5, 5, 5, 975, 0, 975, 975, 975, 975, 975, 975, 975, 5, 5, 3475301562626150406, 975, 975, 975, 975, 975, 975, 975, 5, 975, 975, 5, 5, 3398538264669769734, 4193710275590123526, 1572785961627023498, 2552212786254636274, 0, 975, 975, 975, 975, 5, 975, 0, 975, 975, 975, 975, 3442633658282799294, 3556058106371985606] ++ tail) = some tail from by
      intro tail
      rfl) suffix834
  | decide +kernel

theorem ok_root_8_11_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_8.l T4_11.r T5_0.l suffix834 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_8.l T4_11.r T5_0.l ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_8_11_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_8.l T4_11.r T5_0.r suffix836 = some suffix915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_8.l T4_11.r T5_0.r ([0, 17, 4203205752630403078, 0, 975, 975, 975, 975, 975, 975, 87, 5, 3735298184112992262, 17, 4202894563665481734, 975, 975, 975, 975, 975, 975, 17, 975, 975, 0, 975, 975, 975, 975, 87, 87, 87, 87, 975, 3727046148631724038, 4077386746485997574, 4014775529758244870, 975, 975, 975, 975, 975, 87, 87, 87, 975, 975, 975, 975, 3985693188800455842, 4607637482662633862, 3923741557835632646, 3807592423189737478, 4320040252919799814, 0, 975, 975, 975, 975, 975, 975, 0, 975, 975, 975, 87, 975, 975, 975, 975, 975, 975, 975, 975, 17, 4607267918601815290, 17, 4401574422438969350, 4607672357998305830] ++ tail) = some tail from by
      intro tail
      rfl) suffix915
  | decide +kernel

theorem ok_root_8_11_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_8.r T4_11.l T5_0.l suffix915 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_8.r T4_11.l T5_0.l ([0, 5, 1366091728469097054, 1704096981287803090, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 817863804409371218, 215014283413412482, 1236206276308220458, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 5, 5, 5, 5, 1596414974286608674, 1964894594982214514, 5, 1036858098855181426, 1568496600236038722, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 7804385584806906, 1015266132035451794, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 5, 2184695624585181986, 5, 1461034362416413234, 1622075391051038230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_8_11_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.l.l T5_0.r.l suffix1023 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.l.l T5_0.r.l ([1258514948712036590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_8_11_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.l.l T5_0.r.r suffix1024 = some suffix1025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.l.l T5_0.r.r ([1859260975462651218] ++ tail) = some tail from by
      intro tail
      rfl) suffix1025
  | decide +kernel

theorem ok_root_8_11_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.l.r T5_0.r.l suffix1025 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.l.r T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 5, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_8_11_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.l.r T5_0.r.r suffix1058 = some suffix1091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.l.r T5_0.r.r ([0, 975, 2570671387315077966, 975, 975, 1508631114992366658, 2030529702915818690, 663, 87, 5, 5, 3092724558302146566, 3228029807102226470, 5, 13, 663, 2678880923431408094, 975, 975, 975, 975, 663, 2048368179853813234, 663, 975, 5, 13, 975, 975, 663, 13, 663, 2651657015858479998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1091
  | decide +kernel

theorem ok_root_8_11_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.l.l T5_0.r.l suffix1091 = some suffix1092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.l.l T5_0.r.l ([8652238268291522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1092
  | decide +kernel

theorem ok_root_8_11_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.l.l T5_0.r.r suffix1092 = some suffix1093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.l.l T5_0.r.r ([783428429708302362] ++ tail) = some tail from by
      intro tail
      rfl) suffix1093
  | decide +kernel

theorem ok_root_8_11_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.l.r T5_0.r.l suffix1093 = some suffix1126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.l.r T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 23, 23, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1126
  | decide +kernel

theorem ok_root_8_11_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.l.r T5_0.r.r suffix1126 = some suffix1159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.l.r T5_0.r.r ([0, 663, 1391361603239036498, 663, 1607481608828265866, 663, 720571729452132378, 663, 810643782070396850, 663, 13, 663, 2048728819068810134, 663, 13, 663, 1283521545334232442, 663, 13, 663, 663, 663, 13, 663, 663, 663, 13, 663, 663, 663, 13, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1159
  | decide +kernel

theorem ok_root_8_11_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.l.l T5_0.r.l suffix1159 = some suffix1160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.l.l T5_0.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1160
  | decide +kernel

theorem ok_root_8_11_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.l.l T5_0.r.r suffix1160 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.l.l T5_0.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_11_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.l.r T5_0.r.l suffix1161 = some suffix1178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.l.r T5_0.r.l ([0, 5, 663, 5, 663, 663, 663, 663, 5, 5, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1178
  | decide +kernel

theorem ok_root_8_11_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.l.r T5_0.r.r suffix1178 = some suffix1179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.l.r T5_0.r.r ([2957822625050292398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1179
  | decide +kernel

theorem ok_root_8_11_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.l.l T5_0.r.l suffix1179 = some suffix1180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.l.l T5_0.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1180
  | decide +kernel

theorem ok_root_8_11_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.l.l T5_0.r.r suffix1180 = some suffix1181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.l.l T5_0.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1181
  | decide +kernel

theorem ok_root_8_11_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.l.r T5_0.r.l suffix1181 = some suffix1206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.l.r T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 23, 23, 663, 663, 663, 23, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1206
  | decide +kernel

theorem ok_root_8_11_0_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.l.r T5_0.r.r suffix1206 = some suffix1207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.l.r T5_0.r.r ([1940545670427235346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1207
  | decide +kernel

theorem ok_root_8_11_0_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.l.l T5_0.r.l suffix1207 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.l.l T5_0.r.l ([774069386548623402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_8_11_0_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.l.l T5_0.r.r suffix1208 = some suffix1209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.l.l T5_0.r.r ([1849989893760583482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1209
  | decide +kernel

theorem ok_root_8_11_0_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.l.r T5_0.r.l suffix1209 = some suffix1238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.l.r T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 975, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1238
  | decide +kernel

theorem ok_root_8_11_0_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.l.r T5_0.r.r suffix1238 = some suffix1262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.l.r T5_0.r.r ([0, 975, 975, 975, 975, 663, 975, 663, 975, 13, 975, 975, 663, 13, 663, 975, 975, 975, 975, 663, 975, 975, 663, 975] ++ tail) = some tail from by
      intro tail
      rfl) suffix1262
  | decide +kernel

theorem ok_root_8_11_0_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.l.l T5_0.r.l suffix1262 = some suffix1263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.l.l T5_0.r.l ([8519820948814706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1263
  | decide +kernel

theorem ok_root_8_11_0_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.l.l T5_0.r.r suffix1263 = some suffix1264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.l.l T5_0.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1264
  | decide +kernel

theorem ok_root_8_11_0_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.l.r T5_0.r.l suffix1264 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.l.r T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_8_11_0_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.l.r T5_0.r.r suffix1291 = some suffix1314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.l.r T5_0.r.r ([0, 663, 13, 663, 663, 663, 663, 663, 663, 13, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1314
  | decide +kernel

theorem ok_root_8_11_0_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.l.l T5_0.r.l suffix1314 = some suffix1315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.l.l T5_0.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1315
  | decide +kernel

theorem ok_root_8_11_0_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.l.l T5_0.r.r suffix1315 = some suffix1315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.l.l T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1315
  | decide +kernel

theorem ok_root_8_11_0_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.l.r T5_0.r.l suffix1315 = some suffix1325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.l.r T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1325
  | decide +kernel

theorem ok_root_8_11_0_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.l.r T5_0.r.r suffix1325 = some suffix1330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_11.l.r T5_0.r.r ([0, 3407861685496836102, 663, 13, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1330
  | decide +kernel

theorem ok_root_8_11_0_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.l.l T5_0.r.l suffix1330 = some suffix1331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.l.l T5_0.r.l ([531042526736415026] ++ tail) = some tail from by
      intro tail
      rfl) suffix1331
  | decide +kernel

theorem ok_root_8_11_0_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.l.l T5_0.r.r suffix1331 = some suffix1331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.l.l T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1331
  | decide +kernel

theorem ok_root_8_11_0_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.l.r T5_0.r.l suffix1331 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.l.r T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_8_11_0_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.l.r T5_0.r.r suffix1350 = some suffix1364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.l.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_11.l.r T5_0.r.r ([0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1364
  | decide +kernel

theorem ok_root_8_11_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_8.r T4_11.l T5_0.r suffix1022 = some suffix1364 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_8.r T4_11.l T5_0.r suffix1023 = some suffix1364
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1207)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1159)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1024)
            · exact ok_root_8_11_0_b5_b0
            · exact ok_root_8_11_0_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
            · exact ok_root_8_11_0_b5_b2
            · exact ok_root_8_11_0_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
            · exact ok_root_8_11_0_b5_b4
            · exact ok_root_8_11_0_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1126)
            · exact ok_root_8_11_0_b5_b6
            · exact ok_root_8_11_0_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1160)
            · exact ok_root_8_11_0_b5_b8
            · exact ok_root_8_11_0_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
            · exact ok_root_8_11_0_b5_b10
            · exact ok_root_8_11_0_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1180)
            · exact ok_root_8_11_0_b5_b12
            · exact ok_root_8_11_0_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1206)
            · exact ok_root_8_11_0_b5_b14
            · exact ok_root_8_11_0_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1262)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1208)
            · exact ok_root_8_11_0_b5_b16
            · exact ok_root_8_11_0_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1238)
            · exact ok_root_8_11_0_b5_b18
            · exact ok_root_8_11_0_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1263)
            · exact ok_root_8_11_0_b5_b20
            · exact ok_root_8_11_0_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_8_11_0_b5_b22
            · exact ok_root_8_11_0_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1315)
            · exact ok_root_8_11_0_b5_b24
            · exact ok_root_8_11_0_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
            · exact ok_root_8_11_0_b5_b26
            · exact ok_root_8_11_0_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1331)
            · exact ok_root_8_11_0_b5_b28
            · exact ok_root_8_11_0_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1350)
            · exact ok_root_8_11_0_b5_b30
            · exact ok_root_8_11_0_b5_b31

theorem ok_root_8_11_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_8.r T4_11.r T5_0.l suffix1364 = some suffix1486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_8.r T4_11.r T5_0.l ([0, 17, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 3089477724761974930, 1649957200534387282, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 23, 663, 23, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 2135559087921855170, 2225420171805174442, 2802161789268129170, 17, 1956149069788584266, 1974330456626747482, 2594820593718483122, 0, 663, 663, 663, 663, 663, 663, 663, 663, 17, 1559300585628425254, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 2522024249189674166, 17, 17, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 2819261686822308578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1486
  | decide +kernel

theorem ok_root_8_11_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.l suffix1487 = some suffix1520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.l ([0, 663, 87, 663, 87, 663, 87, 663, 87, 663, 663, 663, 4031903050313052166, 663, 663, 663, 663, 663, 663, 663, 87, 663, 87, 663, 87, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1520
  | decide +kernel

theorem ok_root_8_11_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.r suffix1520 = some suffix1553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 3492885746442170374, 3556269676204945414, 87, 87, 663, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 975, 975, 87, 87, 663, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1553
  | decide +kernel

theorem ok_root_8_11_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.l suffix1553 = some suffix1582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.l ([0, 17, 87, 17, 87, 87, 87, 17, 87, 17, 4607339650652221574, 17, 663, 87, 17, 87, 17, 87, 87, 663, 87, 17, 87, 17, 17, 663, 87, 17, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1582
  | decide +kernel

theorem ok_root_8_11_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.r suffix1582 = some suffix1615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1615
  | decide +kernel

theorem ok_root_8_11_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.l suffix1615 = some suffix1648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.l ([0, 663, 87, 663, 87, 23, 23, 23, 23, 663, 663, 663, 663, 23, 23, 23, 23, 663, 663, 663, 87, 663, 663, 663, 87, 663, 663, 663, 663, 663, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix1648
  | decide +kernel

theorem ok_root_8_11_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.r suffix1648 = some suffix1681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.r ([0, 87, 87, 87, 87, 87, 87, 23, 87, 663, 87, 87, 87, 23, 663, 23, 23, 87, 87, 87, 87, 87, 87, 87, 87, 663, 87, 87, 87, 663, 663, 23, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1681
  | decide +kernel

theorem ok_root_8_11_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.l suffix1681 = some suffix1714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.l ([0, 663, 87, 2864588426318555394, 87, 663, 23, 2135621004170127946, 87, 663, 87, 3188777230552569626, 87, 23, 23, 663, 23, 663, 87, 663, 87, 663, 87, 663, 87, 663, 87, 663, 87, 663, 23, 663, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1714
  | decide +kernel

theorem ok_root_8_11_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.r suffix1714 = some suffix1747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_11.r.r T5_0.r.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 23, 23, 23, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 23, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix1747
  | decide +kernel

theorem ok_root_8_11_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.l suffix1747 = some suffix1772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.l ([0, 663, 5, 17, 3798093912727982086, 663, 663, 663, 663, 663, 663, 663, 5, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1772
  | decide +kernel

theorem ok_root_8_11_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.r suffix1772 = some suffix1797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.l T5_0.r.r ([0, 5, 3466145224608354310, 3744542534608867334, 3726896954067640326, 663, 3245846774152531974, 3528659945970479110, 3565066224116314118, 5, 5, 3461158805351985158, 3483984057462919174, 3609882498352517126, 3646244894658199558, 4050532025481764870, 3987964724857487366, 663, 3426025463140642838, 663, 3862206622208909318, 663, 13, 663, 3673064585707917318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1797
  | decide +kernel

theorem ok_root_8_11_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.l suffix1797 = some suffix1798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.l ([4201866171788956318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1798
  | decide +kernel

theorem ok_root_8_11_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.r suffix1798 = some suffix1823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_11.r.r T5_0.r.r ([0, 4122220767334141958, 4023633504409296902, 4571846677319475206, 4356337279135539206, 3996295899343228934, 87, 4535879521394491398, 87, 3807373387558629382, 3753751752230367238, 4212046812605976582, 4059486671399174150, 4590133231179399174, 4392646976079331334, 17, 87, 663, 87, 87, 87, 4158310973879382022, 4041788382868422662, 4607875345631862902, 4473465822125760518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1823
  | decide +kernel

theorem ok_root_8_11_0_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.l suffix1823 = some suffix1856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.l ([0, 663, 663, 663, 23, 23, 23, 23, 23, 663, 663, 663, 663, 23, 23, 23, 23, 663, 663, 663, 663, 23, 23, 23, 23, 663, 663, 663, 663, 663, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix1856
  | decide +kernel

theorem ok_root_8_11_0_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.r suffix1856 = some suffix1889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.l T5_0.r.r ([0, 663, 2841124927593705478, 663, 3263790958368952326, 23, 23, 23, 23, 663, 5, 663, 3281647336248766470, 23, 23, 23, 23, 663, 663, 663, 87, 23, 663, 23, 23, 663, 663, 663, 663, 23, 663, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix1889
  | decide +kernel

theorem ok_root_8_11_0_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.l suffix1889 = some suffix1922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.l ([0, 663, 663, 3508480027353666826, 4264917398776967598, 23, 23, 23, 23, 663, 663, 17, 4301350446842236934, 23, 23, 23, 23, 663, 663, 663, 663, 23, 23, 663, 23, 663, 663, 663, 663, 23, 23, 663, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix1922
  | decide +kernel

theorem ok_root_8_11_0_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.r suffix1922 = some suffix1955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_11.r.r T5_0.r.r ([0, 663, 87, 87, 87, 23, 23, 23, 23, 3609452523850174470, 3609882725759291398, 4095085249203417094, 3978606518599700486, 23, 23, 23, 23, 87, 87, 87, 87, 23, 23, 23, 23, 663, 663, 663, 4455618368986726406, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix1955
  | decide +kernel

theorem ok_root_8_11_0_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.l suffix1955 = some suffix1986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.l ([0, 663, 663, 663, 663, 663, 663, 663, 87, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix1986
  | decide +kernel

theorem ok_root_8_11_0_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.r suffix1986 = some suffix2019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.l T5_0.r.r ([0, 975, 87, 87, 87, 87, 87, 87, 87, 663, 975, 975, 87, 663, 663, 87, 87, 975, 975, 975, 87, 663, 975, 87, 87, 975, 975, 975, 975, 663, 663, 663, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix2019
  | decide +kernel

theorem ok_root_8_11_0_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.l suffix2019 = some suffix2030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.l ([0, 87, 663, 87, 87, 975, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix2030
  | decide +kernel

theorem ok_root_8_11_0_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.r suffix2030 = some suffix2061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_11.r.r T5_0.r.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 975, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix2061
  | decide +kernel

theorem ok_root_8_11_0_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.l suffix2061 = some suffix2094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_11.r.l T5_0.r.l ([0, 663, 663, 663, 87, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix2094
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
