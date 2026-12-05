import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_05.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_5_5 : run_root_2_5 T5_5 suffix1766 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_5 ([0, 7786099932817546, 1561069024273214034, 7956717458782634, 6959782433712786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_2_5_6 : run_root_2_5 T5_6 suffix1771 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_2_5_7 : run_root_2_5 T5_7 suffix1771 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_2_5_8 : run_root_2_5 T5_8 suffix1771 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_2_5_9 : run_root_2_5 T5_9 suffix1771 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_2_5_10 : run_root_2_5 T5_10 suffix1771 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_2_5_11 : run_root_2_5 T5_11 suffix1771 = some suffix1771 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1771
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix78 = some suffix1771 := by
  have h12 : allH [] run_root_2_5 suffix1771 = some suffix1771 := rfl
  have h11 := prepend (f := run_root_2_5) ok_root_2_5_11 h12
  have h10 := prepend (f := run_root_2_5) ok_root_2_5_10 h11
  have h9 := prepend (f := run_root_2_5) ok_root_2_5_9 h10
  have h8 := prepend (f := run_root_2_5) ok_root_2_5_8 h9
  have h7 := prepend (f := run_root_2_5) ok_root_2_5_7 h8
  have h6 := prepend (f := run_root_2_5) ok_root_2_5_6 h7
  have h5 := prepend (f := run_root_2_5) ok_root_2_5_5 h6
  have h4 := prepend (f := run_root_2_5) ok_root_2_5_4 h5
  have h3 := prepend (f := run_root_2_5) ok_root_2_5_3 h4
  have h2 := prepend (f := run_root_2_5) ok_root_2_5_2 h3
  have h1 := prepend (f := run_root_2_5) ok_root_2_5_1 h2
  have h0 := prepend (f := run_root_2_5) ok_root_2_5_0 h1
  exact h0

theorem ok_root_2_6 : run_root_2 T4_6 suffix1771 = some suffix1812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([2452389299108711566, 0, 1264798681048857646, 2092769724614740794, 188034077117931014, 1124232707918073350, 0, 8399543856966130, 0, 21, 0, 2039408316490254082, 1400354278478644770, 1796336570814080746, 179658353150409290, 1372796784759220410, 197902356315965546, 1759824508369373434, 972072534997223634, 0, 612487625637819762, 999797090067920378, 396314053569410474, 8319249667094530, 21, 8574267012233354, 8177833918232634, 7453655605086914, 21, 0, 197173216922053562, 7752606003284610, 935371571300715402, 7787845597834122, 7022393149672574, 0, 21, 7575928568928866, 21, 0, 7777955953661922] ++ tail) = some tail from by
      intro tail
      rfl) suffix1812
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix1812 = some suffix1812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1812
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix1812 = some suffix1812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1812
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix1812 = some suffix1812 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1812
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix1812 = some suffix1813 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([1840725899631037598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1813
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix1813 = some suffix1816 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([0, 0, 2812990553212152730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1816
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix65 = some suffix1816 := by
  have h12 : allH [] run_root_2 suffix1816 = some suffix1816 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_5.v).add T3_3.v).add v.v) T1_1 T2_5 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix1816 = some suffix1825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([0, 0, 2921703042717167294, 3011911856387268398, 2651066055317209086, 0, 5, 2317580082861841526, 494645623211957590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1825
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix1825 = some suffix1825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1825
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix1825 = some suffix1826 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1826
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix1826 = some suffix1827 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([4508107778730952578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1827
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix1827 = some suffix1829 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1829
  | decide +kernel

noncomputable def run_root_3_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_3.v).add T4_5.v).add v.v) T1_1 T2_5 T3_3 T4_5 v

theorem ok_root_3_5_0 : run_root_3_5 T5_0 suffix1829 = some suffix1829 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1829
  | decide +kernel

theorem ok_root_3_5_1 : run_root_3_5 T5_1 suffix1829 = some suffix1829 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1829
  | decide +kernel

theorem ok_root_3_5_2 : run_root_3_5 T5_2 suffix1829 = some suffix1829 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1829
  | decide +kernel

theorem ok_root_3_5_3 : run_root_3_5 T5_3 suffix1829 = some suffix1833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_3 ([0, 2992046601525129214, 2560624789955472526, 2027960613796909054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1833
  | decide +kernel

theorem ok_root_3_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.l T3_3.l T4_5.l T5_4.l suffix1834 = some suffix1834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.l T3_3.l T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1834
  | decide +kernel

theorem ok_root_3_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.l T3_3.l T4_5.l T5_4.r suffix1834 = some suffix1834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.l T3_3.l T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1834
  | decide +kernel

theorem ok_root_3_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.l T3_3.l T4_5.r T5_4.l suffix1834 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.l T3_3.l T4_5.r T5_4.l ([1678489909526654414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_3_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.l T3_3.l T4_5.r T5_4.r suffix1835 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.l T3_3.l T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_3_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.l T3_3.r T4_5.l T5_4.l suffix1835 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.l T3_3.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_3_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.l T3_3.r T4_5.l T5_4.r suffix1835 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.l T3_3.r T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_3_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.l T3_3.r T4_5.r T5_4.l suffix1835 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.l T3_3.r T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_3_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.l T3_3.r T4_5.r T5_4.r suffix1835 = some suffix1835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.l T3_3.r T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1835
  | decide +kernel

theorem ok_root_3_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.r T3_3.l T4_5.l T5_4.l suffix1835 = some suffix1880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.r T3_3.l T4_5.l T5_4.l ([0, 1929732200054714366, 1290474813297704894, 2576573900944986110, 3743763859653750782, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 531, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 2604461938035994622, 1, 2459244992692105214, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 2107901395421327358] ++ tail) = some tail from by
      intro tail
      rfl) suffix1880
  | decide +kernel

theorem ok_root_3_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.r T3_3.l T4_5.l T5_4.r suffix1880 = some suffix1916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.r T3_3.l T4_5.l T5_4.r ([0, 1281599556092697742, 2073115987613986006, 0, 531, 119, 531, 119, 531, 531, 119, 531, 531, 531, 119, 531, 119, 119, 119, 119, 119, 531, 119, 119, 119, 531, 119, 119, 1542685189614009026, 3347458758135680774, 13, 1666415562263670782, 1158221467606667262, 978829239228005758, 1522748931227783166, 1397549655229914390] ++ tail) = some tail from by
      intro tail
      rfl) suffix1916
  | decide +kernel

theorem ok_root_3_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.r T3_3.l T4_5.r T5_4.l suffix1916 = some suffix2067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.r T3_3.l T4_5.r T5_4.l ([0, 1849679721032862854, 891005392358342198, 1399922110279850538, 0, 119, 119, 119, 119, 119, 119, 119, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 9, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 0, 119, 119, 119, 119, 119, 9, 1200176290152828926, 457266048097566718, 9, 269263474162949518, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 2020395454048430994, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 2415075761961324542, 0, 119, 119, 119, 119, 119, 119, 9, 1660168223287192622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2067
  | decide +kernel

theorem ok_root_3_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.r T3_3.l T4_5.r T5_4.r suffix2067 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.r T3_3.l T4_5.r T5_4.r ([0, 593582352953711750, 549215829393144426, 0, 119, 531, 119, 531, 119, 531, 119, 531, 119, 531, 119, 531, 119, 531, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 1043612463032695266, 0, 119, 531, 9, 119, 119, 531, 1859984258311197754, 1508703058198680714, 119, 531, 9, 1616789440564941994, 119, 119, 119, 738358351456368338, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 801197257977231338, 0, 119, 531, 119, 531, 119, 119, 119, 119, 119, 1489284108037798394, 1715323119561349330, 1228959894258841682, 7107575933574878, 7913280760487006, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 141960152394603854, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 7767832389434066, 0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 799283387666488574, 1816768374496034398, 467020421573638970] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_3_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.r T3_3.r T4_5.l T5_4.l suffix2233 = some suffix2233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.r T3_3.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2233
  | decide +kernel

theorem ok_root_3_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.r T3_3.r T4_5.l T5_4.r suffix2233 = some suffix2234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.r T3_3.r T4_5.l T5_4.r ([2784895834077883430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2234
  | decide +kernel

theorem ok_root_3_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.r T3_3.r T4_5.r T5_4.l suffix2234 = some suffix2235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.r T3_3.r T4_5.r T5_4.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2235
  | decide +kernel

theorem ok_root_3_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.r T3_3.r T4_5.r T5_4.r suffix2235 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.r T3_3.r T4_5.r T5_4.r ([0, 1388428174164738046, 1151392028207086934, 944217074983500674] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_3_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.l T3_3.l T4_5.l T5_4.l suffix2239 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.l T3_3.l T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_3_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.l T3_3.l T4_5.l T5_4.r suffix2239 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.l T3_3.l T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_3_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.l T3_3.l T4_5.r T5_4.l suffix2239 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.l T3_3.l T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_3_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.l T3_3.l T4_5.r T5_4.r suffix2239 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.l T3_3.l T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_3_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.l T3_3.r T4_5.l T5_4.l suffix2239 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.l T3_3.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_3_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.l T3_3.r T4_5.l T5_4.r suffix2239 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.l T3_3.r T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_3_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.l T3_3.r T4_5.r T5_4.l suffix2239 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.l T3_3.r T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_3_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.l T3_3.r T4_5.r T5_4.r suffix2239 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.l T3_3.r T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_3_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.r T3_3.l T4_5.l T5_4.l suffix2239 = some suffix2241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.r T3_3.l T4_5.l T5_4.l ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2241
  | decide +kernel

theorem ok_root_3_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.r T3_3.l T4_5.l T5_4.r suffix2241 = some suffix2242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.r T3_3.l T4_5.l T5_4.r ([1261118807916531710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2242
  | decide +kernel

theorem ok_root_3_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.r T3_3.l T4_5.r T5_4.l suffix2242 = some suffix2256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.r T3_3.l T4_5.r T5_4.l ([0, 1, 7047707398201014, 1847028602845417470, 1198685414330806270, 1289722075880878078, 357643190404747262, 1531678918793531390, 1685765846194040830, 933822218405433342, 1, 1131405261775015934, 410965047127666686, 897058957236359166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2256
  | decide +kernel

theorem ok_root_3_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.r T3_3.l T4_5.r T5_4.r suffix2256 = some suffix2271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.r T3_3.l T4_5.r T5_4.r ([0, 7091198971190542, 428815310157352958, 5946887940480718, 6642950414212598, 6853541779373126, 896916820612542462, 185672620610019326, 15315597126115326, 6659671116717446, 509475878525792254, 5992263413796542, 6343695086492950, 194699081748103166, 5991602257714790] ++ tail) = some tail from by
      intro tail
      rfl) suffix2271
  | decide +kernel

theorem ok_root_3_5_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.r T3_3.r T4_5.l T5_4.l suffix2271 = some suffix2271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.r T2_5.r T3_3.r T4_5.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2271
  | decide +kernel

theorem ok_root_3_5_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.r T3_3.r T4_5.l T5_4.r suffix2271 = some suffix2271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.r T2_5.r T3_3.r T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2271
  | decide +kernel

theorem ok_root_3_5_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.r T3_3.r T4_5.r T5_4.l suffix2271 = some suffix2272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.r T2_5.r T3_3.r T4_5.r T5_4.l ([2035968550667956222] ++ tail) = some tail from by
      intro tail
      rfl) suffix2272
  | decide +kernel

theorem ok_root_3_5_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.r T3_3.r T4_5.r T5_4.r suffix2272 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_3.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.r T2_5.r T3_3.r T4_5.r T5_4.r ([0, 645493883231944702, 222532990805212838] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_3_5_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_3.v).add T4_5.v).add T5_4.v) T1_1 T2_5 T3_3 T4_5 T5_4 suffix1833 = some suffix2275 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_5 T3_3 T4_5 T5_4 suffix1834 = some suffix2275
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1834)
            · exact ok_root_3_5_4_b0
            · exact ok_root_3_5_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_3_5_4_b2
            · exact ok_root_3_5_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_3_5_4_b4
            · exact ok_root_3_5_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1835)
            · exact ok_root_3_5_4_b6
            · exact ok_root_3_5_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2233)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1880)
            · exact ok_root_3_5_4_b8
            · exact ok_root_3_5_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2067)
            · exact ok_root_3_5_4_b10
            · exact ok_root_3_5_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2233)
            · exact ok_root_3_5_4_b12
            · exact ok_root_3_5_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2235)
            · exact ok_root_3_5_4_b14
            · exact ok_root_3_5_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_3_5_4_b16
            · exact ok_root_3_5_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_3_5_4_b18
            · exact ok_root_3_5_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_3_5_4_b20
            · exact ok_root_3_5_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_3_5_4_b22
            · exact ok_root_3_5_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2241)
            · exact ok_root_3_5_4_b24
            · exact ok_root_3_5_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_3_5_4_b26
            · exact ok_root_3_5_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
            · exact ok_root_3_5_4_b28
            · exact ok_root_3_5_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
            · exact ok_root_3_5_4_b30
            · exact ok_root_3_5_4_b31

theorem ok_root_3_5_5 : run_root_3_5 T5_5 suffix2275 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_5 ([0, 2173215525766376010, 1070510915754343018, 2074365031578090122, 6598438295977046] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_3_5_6 : run_root_3_5 T5_6 suffix2280 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_3_5_7 : run_root_3_5 T5_7 suffix2280 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_3_5_8 : run_root_3_5 T5_8 suffix2280 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_3_5_9 : run_root_3_5 T5_9 suffix2280 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_3_5_10 : run_root_3_5 T5_10 suffix2280 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_3_5_11 : run_root_3_5 T5_11 suffix2280 = some suffix2280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2280
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix1829 = some suffix2280 := by
  have h12 : allH [] run_root_3_5 suffix2280 = some suffix2280 := rfl
  have h11 := prepend (f := run_root_3_5) ok_root_3_5_11 h12
  have h10 := prepend (f := run_root_3_5) ok_root_3_5_10 h11
  have h9 := prepend (f := run_root_3_5) ok_root_3_5_9 h10
  have h8 := prepend (f := run_root_3_5) ok_root_3_5_8 h9
  have h7 := prepend (f := run_root_3_5) ok_root_3_5_7 h8
  have h6 := prepend (f := run_root_3_5) ok_root_3_5_6 h7
  have h5 := prepend (f := run_root_3_5) ok_root_3_5_5 h6
  have h4 := prepend (f := run_root_3_5) ok_root_3_5_4 h5
  have h3 := prepend (f := run_root_3_5) ok_root_3_5_3 h4
  have h2 := prepend (f := run_root_3_5) ok_root_3_5_2 h3
  have h1 := prepend (f := run_root_3_5) ok_root_3_5_1 h2
  have h0 := prepend (f := run_root_3_5) ok_root_3_5_0 h1
  exact h0

theorem ok_root_3_6 : run_root_3 T4_6 suffix2280 = some suffix2319 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 2029050891186662518, 0, 0, 9, 1498703171221694738, 9, 0, 1544345505209005770, 837666687791658530, 9, 494918917001173250, 17431099932145826, 1174628063170148674, 494759737485687042, 9, 0, 9, 0, 1462037237278690130, 476021335775947782, 1133273919020477394, 6811346556186102, 33507539730694142, 0, 7619839824100170, 7504967396457058, 8319532208298314, 7672503992081558, 7531140558371634, 6898603879603270, 6696224660168094, 6827694229929022, 1992740236939619390, 934402897263156574, 0, 8274290050775242, 7109624607087170, 6924459189296222] ++ tail) = some tail from by
      intro tail
      rfl) suffix2319
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix2319 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([535452224180581770] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix2320 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix2320 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix2320 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0, 0, 530560471178272006, 7940862750215214, 1543611134520216450, 710678617749433358, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix2327 = some suffix2438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_11 ([0, 1723802828111875238, 9, 2435129874246306878, 0, 1750974285874596966, 0, 710862674278002070, 1134350151925149206, 1246632760390012126, 1026009232516427038, 1534977167923252558, 1363902014863838614, 1134121925953015046, 0, 368668370514300390, 882236628211871334, 567099123764293326, 764862121269382494, 431675042530209206, 1183846068008594910, 954250551022071350, 21, 872983619388927302, 530806933581041054, 0, 1724365486006832726, 0, 1607386305033883326, 1463403144252509998, 1, 1008346471568977478, 2057025761237445646, 1786959454615325894, 2255263240959159438, 2138398555223977342, 0, 1661051826908343542, 9, 1273619371350510774, 1697010177873849574, 1561963821833383206, 9, 9, 9, 1733012792772005054, 1336696068513418422, 9, 0, 1562025463203867966, 1071010259166235886, 809871969781992758, 1417919079811034478, 1237871954818567614, 1327645172261235846, 1125044890529688766, 1624996856358530302, 1498984139391380806, 764712871155920030, 1125088553167424750, 845944669956656438, 1336669877802699934, 1116072798337641686, 0, 1958332996232777094, 1877356198229937622, 1, 9, 2021366047937776990, 2390827990961851990, 1625014147897093422, 1778039932823153886, 2102386800635768206, 0, 1796405814275919414, 1706465849022942878, 2301081153208315774, 2337277153362378750, 1976435673499594166, 1940547717047905822, 2454063138057842398, 2553379910270369686, 1462972599551290750, 1273935876080037334, 1, 1814596143235362574, 1652018393993211166, 1517024874640289134, 2075497204396158462, 2048660444844084870, 7831031628328278, 0, 1651495241207303198, 809537924405734670, 0, 0, 1237687254045330670, 945058977411353918, 1426741793040682150, 1183644316214725862, 1796089532884397390, 1652124033008479678, 0, 7940923453639838, 503890812859162622, 8715742821895846, 1661263895857209086, 7585137229016446, 7752442752339014, 260416395958616062, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2438
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix1816 = some suffix2438 := by
  have h12 : allH [] run_root_3 suffix2438 = some suffix2438 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add v.v) T1_1 T2_5 T3_4 v L5

noncomputable def run_root_4_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add T4_0.v).add v.v) T1_1 T2_5 T3_4 T4_0 v

theorem ok_root_4_0_0 : run_root_4_0 T5_0 suffix2438 = some suffix2438 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2438
  | decide +kernel

theorem ok_root_4_0_1 : run_root_4_0 T5_1 suffix2438 = some suffix2439 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2439
  | decide +kernel

theorem ok_root_4_0_2 : run_root_4_0 T5_2 suffix2439 = some suffix2541 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_2 ([0, 3144770569552617470, 3224582869315373698, 0, 4609047618264833054, 4607961807717317686, 0, 4537077564812074142, 4276106856528616322, 3836130877151125222, 3583670342058515686, 4609153532485016346, 4213039586592430578, 3345040769168711606, 4607767762054913294, 4275029756598033322, 3628758903485079550, 3452951878264954318, 4608085335749270242, 4293251623091706274, 0, 17, 0, 4517599296606967850, 4418872240583096226, 3950093838878909834, 4607742263320999586, 4608015182823093778, 4120958186353591450, 4094200617408668722, 3796540502952167274, 3805741379629549282, 3535332240095143242, 4021720853645739554, 0, 471, 471, 471, 471, 471, 803, 803, 803, 471, 471, 803, 471, 471, 803, 471, 471, 471, 803, 803, 803, 471, 471, 803, 803, 4391323714756155026, 17, 3706469300838171658, 0, 0, 3472281724791904866, 3155318580834033662, 3191435717276344182, 3170624479610564606, 0, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 2229302652285890558, 17, 0, 3161533711306663578, 17, 0, 471, 803, 471, 803, 803, 803, 471, 471, 803, 803, 803, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2541
  | decide +kernel

theorem ok_root_4_0_3 : run_root_4_0 T5_3 suffix2541 = some suffix2722 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_3 ([0, 0, 2145967596934011466, 2081543586332032562, 2361392685992196266, 0, 3888973764410481274, 5, 3888930324951865658, 3101653446919462262, 3717124967905630778, 3379645644779034986, 5, 0, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 5, 0, 0, 4338128766678366010, 4203302519096481506, 3914337866772260146, 9, 4590291287378253218, 4212380610829751730, 4067451835966821342, 4022662276326372238, 3689008643879859834, 3554217537745548842, 3490542654718461162, 3405238290617754770, 0, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 3851446686425928890, 4355646933256386122, 5, 3661697307622368174, 3589912529906852702, 3977010536361526498, 3968276136249275554, 0, 3360809267711366610, 9, 3689572384106534002, 9, 0, 1172373085068761674, 1382769612383875070, 1739136050326632554, 0, 3270015995535882666, 2874297714730866882, 2912098561313217686, 0, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 3234792650410301258, 4076643933134788634, 2422944059696056402, 1621585413456834558, 2576410186328045114, 2082302553667672250, 0, 3125566693365392906, 2936767550304953786, 3062454794525132034, 2981539698148222082, 0, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 803, 1531829704208698498, 3886789250750666186, 3815057258183128466, 3251606176485032926, 3188749441860895590, 3625404662122153170, 3616617476912178298, 2648123860609451546, 2459052107636467082, 2882311221629617418, 2756298655229453410, 3413876543591511378, 17, 2828268155118076854, 3287635016461780130, 0, 2711878037574481258, 9, 3054160637275690026, 5, 3062903876430955286, 9, 2522445880759673890, 2675339449413034822, 3368699921229805546, 3108300580968208314] ++ tail) = some tail from by
      intro tail
      rfl) suffix2722
  | decide +kernel

theorem ok_root_4_0_4 : run_root_4_0 T5_4 suffix2722 = some suffix2726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_4 ([0, 9, 2478900439823685130, 1820803753948034602] ++ tail) = some tail from by
      intro tail
      rfl) suffix2726
  | decide +kernel

theorem ok_root_4_0_5 : run_root_4_0 T5_5 suffix2726 = some suffix2727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_5 ([16274975406590090] ++ tail) = some tail from by
      intro tail
      rfl) suffix2727
  | decide +kernel

theorem ok_root_4_0_6 : run_root_4_0 T5_6 suffix2727 = some suffix2727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2727
  | decide +kernel

theorem ok_root_4_0_7 : run_root_4_0 T5_7 suffix2727 = some suffix2727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2727
  | decide +kernel

theorem ok_root_4_0_8 : run_root_4_0 T5_8 suffix2727 = some suffix2727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2727
  | decide +kernel

theorem ok_root_4_0_9 : run_root_4_0 T5_9 suffix2727 = some suffix2727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2727
  | decide +kernel

theorem ok_root_4_0_10 : run_root_4_0 T5_10 suffix2727 = some suffix2727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2727
  | decide +kernel

theorem ok_root_4_0_11 : run_root_4_0 T5_11 suffix2727 = some suffix2727 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2727
  | decide +kernel

theorem ok_root_4_0 : run_root_4 T4_0 suffix2438 = some suffix2727 := by
  have h12 : allH [] run_root_4_0 suffix2727 = some suffix2727 := rfl
  have h11 := prepend (f := run_root_4_0) ok_root_4_0_11 h12
  have h10 := prepend (f := run_root_4_0) ok_root_4_0_10 h11
  have h9 := prepend (f := run_root_4_0) ok_root_4_0_9 h10
  have h8 := prepend (f := run_root_4_0) ok_root_4_0_8 h9
  have h7 := prepend (f := run_root_4_0) ok_root_4_0_7 h8
  have h6 := prepend (f := run_root_4_0) ok_root_4_0_6 h7
  have h5 := prepend (f := run_root_4_0) ok_root_4_0_5 h6
  have h4 := prepend (f := run_root_4_0) ok_root_4_0_4 h5
  have h3 := prepend (f := run_root_4_0) ok_root_4_0_3 h4
  have h2 := prepend (f := run_root_4_0) ok_root_4_0_2 h3
  have h1 := prepend (f := run_root_4_0) ok_root_4_0_1 h2
  have h0 := prepend (f := run_root_4_0) ok_root_4_0_0 h1
  exact h0

theorem ok_root_4_1 : run_root_4 T4_1 suffix2727 = some suffix2732 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([2946790568690194922, 2443239961709779458, 1497676648258234626, 187392987945756666, 7626847549634690] ++ tail) = some tail from by
      intro tail
      rfl) suffix2732
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix2732 = some suffix2734 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([2425170815455349162, 1587554250587088850] ++ tail) = some tail from by
      intro tail
      rfl) suffix2734
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix2734 = some suffix2734 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2734
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_05
