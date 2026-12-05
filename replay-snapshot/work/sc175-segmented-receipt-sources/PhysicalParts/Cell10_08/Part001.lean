import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_08.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_7_11 : run_root_2_7 T5_11 suffix599 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_11 ([0, 5, 3442282130141362474, 2973148830071003642, 0, 5, 5, 2648933628477709342, 5, 2000991374488378686, 5, 2730182800555645938, 5, 0, 3724897484573514098, 4526300200268248658, 3652426997722143042, 3422743635237280210, 4129808163187693162, 3598436398597675682, 3922642494571428026, 0, 3225613437522418290, 5, 2703763048224529258, 5, 4112549250271819778, 3895621145747265938, 3388230314353498554, 3625792032988994234, 3099591795495934746, 5, 3581247896797846058, 3117909135438387986, 3333251545360767906, 3251870586648927026, 3287635818180975378, 0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 5, 39, 39, 39, 39, 39, 39, 39, 807, 39, 39, 39, 39, 39, 39, 807, 2675665083811503446, 39, 39, 39, 39, 39, 39, 2999440892630146286, 0, 807, 3904628344796928170, 39, 3814556386688645554, 4607531930006484218, 4255908858155718338, 39, 4228887234730465178, 4102926934088882482, 3832570725152422330, 3635018645354060330, 3733491559228791498, 4607276946681009882, 4093779288875702322, 4292350256458307618, 4048743284137580842, 807, 807, 39, 807, 807, 4003707630703118066, 39, 3904628516168263634, 807, 3661434179432405394, 807, 807, 4318959132922853122, 3895621196889126962, 807, 3796542065216297242, 3562355129121151330, 0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 3395722123204451066, 3108106868690525082, 3314657261619592170, 2568198220622601350, 2963781050708270238, 3751584882275392146, 3472283033720617658, 3072236109338516494, 3341678781965425710, 3472283557555165994, 3386714190202370826, 3179961989380185246, 3341678781973797950] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix46 = some suffix750 := by
  have h12 : allH [] run_root_2_7 suffix750 = some suffix750 := rfl
  have h11 := prepend (f := run_root_2_7) ok_root_2_7_11 h12
  have h10 := prepend (f := run_root_2_7) ok_root_2_7_10 h11
  have h9 := prepend (f := run_root_2_7) ok_root_2_7_9 h10
  have h8 := prepend (f := run_root_2_7) ok_root_2_7_8 h9
  have h7 := prepend (f := run_root_2_7) ok_root_2_7_7 h8
  have h6 := prepend (f := run_root_2_7) ok_root_2_7_6 h7
  have h5 := prepend (f := run_root_2_7) ok_root_2_7_5 h6
  have h4 := prepend (f := run_root_2_7) ok_root_2_7_4 h5
  have h3 := prepend (f := run_root_2_7) ok_root_2_7_3 h4
  have h2 := prepend (f := run_root_2_7) ok_root_2_7_2 h3
  have h1 := prepend (f := run_root_2_7) ok_root_2_7_1 h2
  have h0 := prepend (f := run_root_2_7) ok_root_2_7_0 h1
  exact h0

noncomputable def run_root_2_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_2.v).add T4_8.v).add v.v) T1_10 T2_8 T3_2 T4_8 v

theorem ok_root_2_8_0 : run_root_2_8 T5_0 suffix750 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_0 ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_8_1 : run_root_2_8 T5_1 suffix752 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_8_2 : run_root_2_8 T5_2 suffix752 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_8_3 : run_root_2_8 T5_3 suffix752 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_8_4 : run_root_2_8 T5_4 suffix752 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_8_5 : run_root_2_8 T5_5 suffix752 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_8_6 : run_root_2_8 T5_6 suffix752 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_8_7 : run_root_2_8 T5_7 suffix752 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_8_8 : run_root_2_8 T5_8 suffix752 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_8_9 : run_root_2_8 T5_9 suffix752 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_2_8_10 : run_root_2_8 T5_10 suffix752 = some suffix870 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_10 ([0, 2264628923650660930, 8178540356836486, 423026111612414530, 0, 666422802173738038, 1345433908488969430, 386875097186573966, 1706208957809797322, 1958234615634770498, 1125526080729909818, 1116554066249022470, 1733098614446594618, 2110798957880810490, 1354735068416843134, 8590496143420630, 16938959145811966, 8063726381899342, 630429188840172098, 0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 8950538722692090, 0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 8519951979994766, 1088087610867326542, 756239707805809670, 0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 255, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 255, 39, 39, 39, 39, 39, 39, 8827282266443134, 242329213724745726, 8775080650780238, 1201001928096489038] ++ tail) = some tail from by
      intro tail
      rfl) suffix870
  | decide +kernel

theorem ok_root_2_8_11 : run_root_2_8 T5_11 suffix870 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_11 ([0, 2830865939401022042, 5, 2534191021785357018, 1713807488584784746, 5, 0, 2118875466898087014, 5, 5, 2641362619801279322, 3117544715642215330, 1840442925104766190, 2577759015400381566, 2632021606829923322, 5, 2119103684406156502, 5, 1496983881369263774, 2351599716401159678, 484527031355359230, 1595720527643680550, 0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 1965234796925820302, 5, 2325276210382249350, 2909737812121099614, 1497282304505028374, 2360887875395919422, 0, 5, 5, 5, 5, 3170542407754849266, 5, 2900326747780365830, 5, 3170542253487963310, 5, 0, 1008019976071683702, 5, 97938004018774014, 1235924768977649662, 718819146904813566, 1757999128354234142, 0, 2297433684229234598, 0, 2442404890639605022, 2882979835297144062, 1866419092861230606, 5, 3126183139957808190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix750 = some suffix1054 := by
  have h12 : allH [] run_root_2_8 suffix1054 = some suffix1054 := rfl
  have h11 := prepend (f := run_root_2_8) ok_root_2_8_11 h12
  have h10 := prepend (f := run_root_2_8) ok_root_2_8_10 h11
  have h9 := prepend (f := run_root_2_8) ok_root_2_8_9 h10
  have h8 := prepend (f := run_root_2_8) ok_root_2_8_8 h9
  have h7 := prepend (f := run_root_2_8) ok_root_2_8_7 h8
  have h6 := prepend (f := run_root_2_8) ok_root_2_8_6 h7
  have h5 := prepend (f := run_root_2_8) ok_root_2_8_5 h6
  have h4 := prepend (f := run_root_2_8) ok_root_2_8_4 h5
  have h3 := prepend (f := run_root_2_8) ok_root_2_8_3 h4
  have h2 := prepend (f := run_root_2_8) ok_root_2_8_2 h3
  have h1 := prepend (f := run_root_2_8) ok_root_2_8_1 h2
  have h0 := prepend (f := run_root_2_8) ok_root_2_8_0 h1
  exact h0

theorem ok_root_2_9 : run_root_2 T4_9 suffix1054 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix1056 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix1056 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix32 = some suffix1056 := by
  have h12 : allH [] run_root_2 suffix1056 = some suffix1056 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_8.v).add T3_3.v).add v.v) T1_10 T2_8 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix1056 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix1056 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix1056 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix1056 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix1056 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix1056 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix1056 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_3.v).add T4_7.v).add v.v) T1_10 T2_8 T3_3 T4_7 v

theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix1058 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix1059 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_3_7_2 : run_root_3_7 T5_2 suffix1059 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_3_7_3 : run_root_3_7 T5_3 suffix1059 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix1059 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix1059 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix1059 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_6 ([3390880671570735830] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix1060 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_7 ([2236960811227560154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix1061 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_8 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix1062 = some suffix1065 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_9 ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1065
  | decide +kernel

theorem ok_root_3_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.l T4_7.l T5_10.l suffix1066 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.l T4_7.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_3_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.l T4_7.l T5_10.r suffix1066 = some suffix1066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.l T4_7.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1066
  | decide +kernel

theorem ok_root_3_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.l T4_7.r T5_10.l suffix1066 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.l T4_7.r T5_10.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_3_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.l T4_7.r T5_10.r suffix1067 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.l T4_7.r T5_10.r ([3047661522032321978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_3_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.r T4_7.l T5_10.l suffix1068 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.r T4_7.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_3_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.r T4_7.l T5_10.r suffix1068 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.r T4_7.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_3_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.r T4_7.r T5_10.l suffix1068 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_3.r T4_7.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_3_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.r T4_7.r T5_10.r suffix1068 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_3.r T4_7.r T5_10.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_3_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.l T4_7.l T5_10.l suffix1069 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.l T4_7.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_3_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.l T4_7.l T5_10.r suffix1069 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.l T4_7.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_3_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.l T4_7.r T5_10.l suffix1069 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.l T4_7.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_3_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.l T4_7.r T5_10.r suffix1069 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.l T4_7.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_3_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.r T4_7.l T5_10.l suffix1069 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.r T4_7.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_3_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.r T4_7.l T5_10.r suffix1069 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.r T4_7.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_3_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.r T4_7.r T5_10.l suffix1069 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_3.r T4_7.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_3_7_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.r T4_7.r T5_10.r suffix1069 = some suffix1069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_3.r T4_7.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1069
  | decide +kernel

theorem ok_root_3_7_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.l T4_7.l T5_10.l suffix1069 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.l T4_7.l T5_10.l ([2867680264902402590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_3_7_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.l T3_3.l T4_7.l T5_10.r suffix1070 = some suffix1080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.l T3_3.l T4_7.l T5_10.r ([0, 3380831137795572270, 4123186436861935886, 3736026745575784454, 3583369975867801694, 4302759268372840454, 3466417260089540614, 3816959786166616070, 3565065306481033886, 4275271581000213302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1080
  | decide +kernel

theorem ok_root_3_7_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.l T4_7.r T5_10.l suffix1080 = some suffix1095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.l T4_7.r T5_10.l ([0, 13, 13, 13, 13, 13, 2615593034760733654, 13, 2192412999311279442, 13, 13, 2561426694021965106, 2147271450038470290, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1095
  | decide +kernel

theorem ok_root_3_7_10_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.l suffix1096 = some suffix1097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.l ([3011703093950743518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1097
  | decide +kernel

theorem ok_root_3_7_10_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.r suffix1097 = some suffix1098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.r ([3682255653807244022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1098
  | decide +kernel

theorem ok_root_3_7_10_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.l suffix1098 = some suffix1099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.l ([2642553059906946394] ++ tail) = some tail from by
      intro tail
      rfl) suffix1099
  | decide +kernel

theorem ok_root_3_7_10_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.r suffix1099 = some suffix1100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.r ([3119622359466214682] ++ tail) = some tail from by
      intro tail
      rfl) suffix1100
  | decide +kernel

theorem ok_root_3_7_10_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.l suffix1100 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_3_7_10_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.r suffix1101 = some suffix1102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.r ([3565417149782843798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1102
  | decide +kernel

theorem ok_root_3_7_10_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.l suffix1102 = some suffix1103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1103
  | decide +kernel

theorem ok_root_3_7_10_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.r suffix1103 = some suffix1104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.r ([3218789511888790374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1104
  | decide +kernel

theorem ok_root_3_7_10_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.l suffix1104 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.l ([3002528769070794098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

theorem ok_root_3_7_10_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.r suffix1105 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.r ([3627799282533328330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_3_7_10_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.l suffix1106 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.l ([2624419914283894474] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_3_7_10_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.r suffix1107 = some suffix1108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.r ([3173375284268136306] ++ tail) = some tail from by
      intro tail
      rfl) suffix1108
  | decide +kernel

theorem ok_root_3_7_10_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.l suffix1108 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_3_7_10_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.r suffix1109 = some suffix1110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.r ([3610162875162518414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1110
  | decide +kernel

theorem ok_root_3_7_10_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.l suffix1110 = some suffix1111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1111
  | decide +kernel

theorem ok_root_3_7_10_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.r suffix1111 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.r ([3227568012900664642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel

theorem ok_root_3_7_10_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.l suffix1112 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.l ([0, 255, 3416798362129867326, 255, 255, 3155835874078851638, 3461913523098444102, 2921749848466547486, 3173832680444133998, 255, 255, 255, 255, 1363, 3475309972913603102, 1363, 1363, 255, 255, 255, 255, 3164887053748552062, 3565496314486267942, 1363, 3209896661759918478, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_3_7_10_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.r suffix1145 = some suffix1178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.r ([0, 4033351706789060846, 4608924629314838734, 1483, 4240042618561118710, 3943473253781512198, 4321107626200121350, 3574397960775336302, 4276396630336512006, 3952058395575034550, 4374526617353208646, 255, 4014607876911940706, 4015346104339071238, 4545997251001745622, 3601261229074514558, 4222089715393405430, 1483, 4608538214907543710, 255, 1483, 3880203402988847110, 4284780276995260422, 1483, 1483, 255, 4608252428093424278, 255, 255, 4186271981389512710, 4608687503835152510, 255, 1483] ++ tail) = some tail from by
      intro tail
      rfl) suffix1178
  | decide +kernel

theorem ok_root_3_7_10_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.l suffix1178 = some suffix1211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.l ([0, 255, 39, 2237484180007208370, 39, 13, 2894737046812042094, 13, 2615654607327888466, 255, 255, 255, 39, 1363, 1363, 1363, 2597561044115162410, 255, 255, 255, 39, 1363, 2849789011368116934, 2309603346545640562, 2480687355861140462, 255, 255, 255, 39, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1211
  | decide +kernel

theorem ok_root_3_7_10_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.r suffix1211 = some suffix1244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 3218807104142041782, 39, 39, 39, 39, 39, 39, 39, 3227682362202416070, 3862162178859131678, 39, 39, 39, 39, 39, 39, 1483, 39, 39, 39, 39, 39, 39, 39, 255, 1483, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix1244
  | decide +kernel

theorem ok_root_3_7_10_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.l suffix1244 = some suffix1245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.l ([3164869461579268486] ++ tail) = some tail from by
      intro tail
      rfl) suffix1245
  | decide +kernel

theorem ok_root_3_7_10_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.r suffix1245 = some suffix1246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.r ([3808321481837477894] ++ tail) = some tail from by
      intro tail
      rfl) suffix1246
  | decide +kernel

theorem ok_root_3_7_10_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.l suffix1246 = some suffix1247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.l ([2795710631417258830] ++ tail) = some tail from by
      intro tail
      rfl) suffix1247
  | decide +kernel

theorem ok_root_3_7_10_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.r suffix1247 = some suffix1280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.r ([0, 3308923077054136758, 3817504379731615862, 3020829040251929286, 3443916716758098398, 3381024651481858278, 3745526053408980998, 3146929829768135142, 3511523487634735334, 3299801528732435110, 3844350055861486006, 959, 3443758387301401374, 13, 3817477991486038198, 13, 3493385943973634558, 1483, 1483, 959, 39, 3444048752332898310, 3700270583945928710, 3183028995414122726, 3583484547719593990, 1363, 1483, 959, 959, 1363, 3907339169615667206, 959, 959] ++ tail) = some tail from by
      intro tail
      rfl) suffix1280
  | decide +kernel

theorem ok_root_3_7_10_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.l suffix1280 = some suffix1305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 1363, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1305
  | decide +kernel

theorem ok_root_3_7_10_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.r suffix1305 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.r ([0, 255, 4176245303194547498, 255, 3843321798008239674, 4006154273172415070, 4356661597806379766, 3637149288822825878, 4041734898943509514, 255, 9, 1363, 3897487984220313002, 255, 255, 255, 255, 255, 4608441290791068214, 255, 255, 255, 255, 255, 255, 255, 17, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_3_7_10_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.l suffix1334 = some suffix1366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 1363, 1363, 255, 255, 255, 255, 255, 1363, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1366
  | decide +kernel

theorem ok_root_3_7_10_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.r suffix1366 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.r ([0, 255, 3465362313728104290, 39, 39, 1363, 3699795406999381282, 2858483949864740346, 39, 255, 255, 255, 2965682734724487642, 255, 3573527723593455290, 1363, 3218059874940909530, 255, 255, 39, 39, 255, 255, 255, 39, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_3_7_10_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.l suffix1399 = some suffix1400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.l ([3119648747452449590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1400
  | decide +kernel

theorem ok_root_3_7_10_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.r suffix1400 = some suffix1401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.r ([4024107012972437966] ++ tail) = some tail from by
      intro tail
      rfl) suffix1401
  | decide +kernel

theorem ok_root_3_7_10_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.l suffix1401 = some suffix1402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.l ([2723499105860166882] ++ tail) = some tail from by
      intro tail
      rfl) suffix1402
  | decide +kernel

theorem ok_root_3_7_10_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.r suffix1402 = some suffix1434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.r ([0, 1363, 3889192538339902206, 1363, 3461614456379311202, 1363, 3844341259760058822, 1363, 3493254002754118422, 1363, 3762898475261584570, 1363, 3443441814262097362, 3880220523398587118, 1363, 3511145256153850938, 1363, 1363, 959, 959, 1363, 1363, 959, 959, 255, 1363, 255, 1363, 1363, 1363, 1363, 1363] ++ tail) = some tail from by
      intro tail
      rfl) suffix1434
  | decide +kernel

theorem ok_root_3_7_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.l T3_3.l T4_7.r T5_10.r suffix1095 = some suffix1434 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_8.l T3_3.l T4_7.r T5_10.r suffix1096 = some suffix1434
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1112)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1100)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1097)
            · exact ok_root_3_7_10_b19_b0
            · exact ok_root_3_7_10_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1099)
            · exact ok_root_3_7_10_b19_b2
            · exact ok_root_3_7_10_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1101)
            · exact ok_root_3_7_10_b19_b4
            · exact ok_root_3_7_10_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
            · exact ok_root_3_7_10_b19_b6
            · exact ok_root_3_7_10_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1105)
            · exact ok_root_3_7_10_b19_b8
            · exact ok_root_3_7_10_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
            · exact ok_root_3_7_10_b19_b10
            · exact ok_root_3_7_10_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1110)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1109)
            · exact ok_root_3_7_10_b19_b12
            · exact ok_root_3_7_10_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1111)
            · exact ok_root_3_7_10_b19_b14
            · exact ok_root_3_7_10_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1280)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
            · exact ok_root_3_7_10_b19_b16
            · exact ok_root_3_7_10_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1211)
            · exact ok_root_3_7_10_b19_b18
            · exact ok_root_3_7_10_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1245)
            · exact ok_root_3_7_10_b19_b20
            · exact ok_root_3_7_10_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1247)
            · exact ok_root_3_7_10_b19_b22
            · exact ok_root_3_7_10_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1305)
            · exact ok_root_3_7_10_b19_b24
            · exact ok_root_3_7_10_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1366)
            · exact ok_root_3_7_10_b19_b26
            · exact ok_root_3_7_10_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
            · exact ok_root_3_7_10_b19_b28
            · exact ok_root_3_7_10_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1402)
            · exact ok_root_3_7_10_b19_b30
            · exact ok_root_3_7_10_b19_b31

theorem ok_root_3_7_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.r T4_7.l T5_10.l suffix1434 = some suffix1434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_3.r T4_7.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1434
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_08
