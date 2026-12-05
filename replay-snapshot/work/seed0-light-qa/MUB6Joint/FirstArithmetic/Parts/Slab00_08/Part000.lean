import MUB6Joint.FirstArithmetic.Parts.Slab00_08.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_0.v).add T2_8.v).add v.v) T1_0 T2_8 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_8.v).add T3_0.v).add v.v) T1_0 T2_8 T3_0 v L5

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_0 ([0, 0, 412065067299773726, 21, 618350423002062710, 51116858212744382, 6722400382201550, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_0_1 : run_root_0 T4_1 suffix9 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix10 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix10 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix11 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([0, 3782104954838494034, 3763975752482147282, 3673965332544187170, 3444004675217746746, 3317833516898896794, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix19 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([0, 13, 13, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix24 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([0, 2532863422009155590, 3571879138434068486, 3010779503316109026, 3271841054058233862, 3953025783134581310, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

noncomputable def run_root_0_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_8.v).add T3_0.v).add T4_8.v).add v.v) T1_0 T2_8 T3_0 T4_8 v

theorem ok_root_0_8_0 : run_root_0_8 T5_0 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_0_8_1 : run_root_0_8 T5_1 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_0_8_2 : run_root_0_8 T5_2 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_0_8_3 : run_root_0_8 T5_3 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_0_8_4 : run_root_0_8 T5_4 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_0_8_5 : run_root_0_8 T5_5 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_0_8_6 : run_root_0_8 T5_6 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_0_8_7 : run_root_0_8 T5_7 suffix31 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_8 T5_7 ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_0_8_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.l T3_0.l T4_8.l T5_8.l suffix34 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.l T3_0.l T4_8.l T5_8.l ([0, 2108711144267108854, 9, 2693678895343353870, 2370531628665462790, 9, 2234847831169491270, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_0_8_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.l T3_0.l T4_8.l T5_8.r suffix42 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.l T3_0.l T4_8.l T5_8.r ([0, 2738194453100057446, 17, 17, 3108123327453450246, 3787533439582483554, 2900324941594174142, 17, 3125618851449823766] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_0_8_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.l T3_0.l T4_8.r T5_8.l suffix51 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.l T3_0.l T4_8.r T5_8.l ([0, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_0_8_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.l T3_0.l T4_8.r T5_8.r suffix55 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.l T3_0.l T4_8.r T5_8.r ([2783231316477568858] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_0_8_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.l T3_0.r T4_8.l T5_8.l suffix56 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.l T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_0_8_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.l T3_0.r T4_8.l T5_8.r suffix56 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.l T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_0_8_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.l T3_0.r T4_8.r T5_8.l suffix56 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.l T3_0.r T4_8.r T5_8.l ([2999729082215744882] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_0_8_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.l T3_0.r T4_8.r T5_8.r suffix57 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.l T3_0.r T4_8.r T5_8.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

theorem ok_root_0_8_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.r T3_0.l T4_8.l T5_8.l suffix58 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.r T3_0.l T4_8.l T5_8.l ([0, 9, 1731635220659433542, 9, 1587019282345780022, 9, 781674513043342794] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_0_8_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.r T3_0.l T4_8.l T5_8.r suffix65 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.r T3_0.l T4_8.l T5_8.r ([0, 5, 1927871593513711450, 1113902044448922058, 2604593907262026246, 3554250911796688634, 0, 1875099618110607902, 2927714364184065074, 9, 17, 9, 17, 1200324113759499182, 2118301517504042650, 9, 1738825197776672962, 9, 2198473551277594154, 2109542177447219206, 3351264136011968766, 1992009435360658054, 3026425473210795098, 2361805114289926150, 3369647729960546382, 9, 3305648100730040750, 1416743435585925502, 2415785563811476570, 1344167700987462662, 2117356599901640218, 1803999960693878910, 2659050226668532502, 9, 2531995268098593686, 0, 5, 17, 4318957662096938802, 17, 17, 3545437131453233418, 4427571151392152822, 3580367027098237874, 17, 13, 3832567971121699010, 2739055916315874294, 3508309151282722522, 13, 13, 0, 13, 13, 9, 1114377032893348378, 800444473434280894, 1777109864841639658, 655837511778362778, 1236194125208238258, 13, 9, 1776626080434075290, 13, 7973778557540138, 935183025437850034, 13, 2478039730994322542, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_0_8_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.r T3_0.l T4_8.r T5_8.l suffix134 = some suffix144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.r T3_0.l T4_8.r T5_8.l ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix144
  | decide +kernel

theorem ok_root_0_8_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.r T3_0.l T4_8.r T5_8.r suffix144 = some suffix180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.r T3_0.l T4_8.r T5_8.r ([0, 17, 0, 17, 9, 9, 17, 9, 17, 9, 17, 17, 9, 17, 9, 9, 1954762224838879522, 9, 17, 9, 2306323938175166066, 9, 17, 17, 2134862693324523770, 2540467258592232962, 17, 17, 739422235397823926, 2287833420403437206, 1370112146722458354, 2161733958165401014, 1955864798778845210, 2792385709010168586, 9, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix180
  | decide +kernel

theorem ok_root_0_8_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.r T3_0.r T4_8.l T5_8.l suffix180 = some suffix180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.l T2_8.r T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix180
  | decide +kernel

theorem ok_root_0_8_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.r T3_0.r T4_8.l T5_8.r suffix180 = some suffix180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.l T2_8.r T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix180
  | decide +kernel

theorem ok_root_0_8_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.r T3_0.r T4_8.r T5_8.l suffix180 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.l T2_8.r T3_0.r T4_8.r T5_8.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

theorem ok_root_0_8_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.r T3_0.r T4_8.r T5_8.r suffix181 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_8.r.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.l T2_8.r T3_0.r T4_8.r T5_8.r ([3036064664453597322] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_0_8_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.l T3_0.l T4_8.l T5_8.l suffix182 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.l T3_0.l T4_8.l T5_8.l ([0, 2487722577219551238, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_0_8_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.l T3_0.l T4_8.l T5_8.r suffix185 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.l T3_0.l T4_8.l T5_8.r ([0, 3118182131477372934, 4607655210724904990, 3225411359447932934, 3985692750932304870, 3288593214716092422, 1, 3208360312845697030, 4607928972123390030] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_0_8_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_8.l T3_0.l T4_8.r T5_8.l suffix194 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_8.l T3_0.l T4_8.r T5_8.l ([2928592685596794886] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_0_8_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_8.l T3_0.l T4_8.r T5_8.r suffix195 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_8.l T3_0.l T4_8.r T5_8.r ([0, 3170612104207696510, 17, 17, 3269849101698711990, 17, 3500298857287385094, 4400024857565455286, 3396829766452273158] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

theorem ok_root_0_8_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.l T3_0.r T4_8.l T5_8.l suffix204 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.l T3_0.r T4_8.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

theorem ok_root_0_8_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.l T3_0.r T4_8.l T5_8.r suffix204 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.r.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.l T3_0.r T4_8.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

theorem ok_root_0_8_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_8.l T3_0.r T4_8.r T5_8.l suffix204 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_8.l T3_0.r T4_8.r T5_8.l ([3261787027176890790] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_0_8_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_8.l T3_0.r T4_8.r T5_8.r suffix205 = some suffix206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.l.v).add T3_0.r.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_8.l T3_0.r T4_8.r T5_8.r ([3562740737136862258] ++ tail) = some tail from by
      intro tail
      rfl) suffix206
  | decide +kernel

theorem ok_root_0_8_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.r T3_0.l T4_8.l T5_8.l suffix206 = some suffix217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.l.v) T1_0.r T2_8.r T3_0.l T4_8.l T5_8.l ([0, 2200379738536361990, 9, 1929803456842170374, 2407043850291412998, 1363663240151093254, 1061399397954790102, 1858228260721828390, 2335506032524034054, 1615751805766082566, 2254844708904108038] ++ tail) = some tail from by
      intro tail
      rfl) suffix217
  | decide +kernel

theorem ok_root_0_8_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.r T3_0.l T4_8.l T5_8.r suffix217 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.l.v).add T4_8.l.v).add T5_8.r.v) T1_0.r T2_8.r T3_0.l T4_8.l T5_8.r ([0, 2983697643059130374, 4284551267155440614, 0, 2335030416713203718, 3406016065136087046, 2199430396974932102, 3571361552343318638, 2497168567371202566, 3334195690794815494, 2415673178331840518, 3441398650690830342, 1741196573522710534, 215, 215, 215, 2083364441603452934, 2956560695681871974, 1893826706312790238, 2919643872180686918, 2479339393394425862, 3343485086190125062, 2406912862160158726, 215, 1, 3271523957243641862, 2542064470510075910, 3352017511744323590, 2056519422543978502, 215, 215, 215, 2281593653160763398, 3028865310153707526, 2128207761474338822, 215, 0, 4607566673765586186, 4607610842122508762, 4120800489965676410, 17, 4607698160465179302, 4264915231810041090, 3986996826141095714, 4400981034632026962, 215, 4607258757606440382, 3834076603567043858, 4481156883566032434, 4607363873248819986, 4608121291406545718, 21, 4607312841524192586, 4607418152943749634, 4608208814804152558, 4607453064137130654, 215, 4401328871148116442, 215, 4607760521447017458, 4230639910312211102, 4608450031538345930, 215, 4607830478453569898, 3216969936764026886, 4607319289936474870, 2318060789563986870, 3236267346489817082, 0, 881874373483073790, 1957552917057377514, 854216063996019662, 215, 13, 13, 1290985745186513534, 1984064342311081026, 13, 13, 134312260229047698, 998523691290744978, 13, 13, 1345737008637816838, 2219197102041248214, 1088641069843161534, 215, 1795815418954584070, 2525191188260991254, 1507369934180384894, 215, 720281279407854134, 1660935465982260610, 332708421812609982, 215, 13, 13, 872964163179164254, 1642652787310605586, 0, 3010709133113276634, 3879288365257669718, 215, 3977651087794855686, 13, 3118188594523191442, 4238797649731263718, 13, 13, 2083231493126388674, 3136431689693626126, 13, 13, 215, 3924579920675076842, 215, 4032068611197594926, 3407254599042553122, 13, 215, 4608326215952735114, 2525094429601675418, 13, 215, 3433854188842729086, 13, 2551772980358535266, 13, 2569453129291457534, 3289536487199066034, 3074192586260078598, 4609699665451405550, 0, 1, 3298757245045088262, 2542249686511493126, 3433346917656821766, 1, 1, 3289389552483205126, 2263720533087010822, 219, 2119394711710957574, 215, 1, 3047029761717063686, 2317473595336736774, 215, 1, 1, 3379664473393160198, 1, 1, 3083243903427092486, 2317632466008743942, 219, 1, 1, 3073885015590051846, 0, 4608565897805578646, 4607902514696684422, 21, 21, 219, 4428641083579185274, 215, 4608174290022845010, 4537201765103005702, 215, 21, 21, 4608373393402339838, 4609559434919735486, 21, 219, 4608530849651091674, 21, 4563943163830026246, 3217762322963873798, 4608661616746864782, 2886108705478504454, 4124307702828184882, 0, 1750920842791739398, 2543624062210961414, 1399552575445098502, 215, 2056949967094792198, 2714422172917960710, 1831647175909081094, 215, 918686245666058246, 1814497657913742142, 558135037382926758, 219, 1481196394318835718, 13, 1089330777166856278, 1805226576727814734, 2021040475458863110, 2723654440923938822, 1795803766656573446, 219, 2804450798987202566, 2083813948299468806, 219, 2058140827438927982, 927518635749294086, 219, 2372891432919363590, 1508016596946862086, 2111709318262853638, 0, 3934615825331254418, 3978834621867735450, 215, 4095436086236048282, 3781343819379765950, 4528264237285308314, 215, 4608731437551892866, 2813645862846805810, 3538035277806729890, 219, 3546664614428126414, 13, 13, 219, 3888972632006654698, 4610653100384964878, 4024055696871909482, 219, 4158750741766736434, 4150955991602475014, 21, 219, 4609066200237795266, 3219462410095916314, 3619223645898160490, 219, 3645937771248012130, 3237133761745064814, 4078748338726295410, 3336212953722975230, 4204480035957356906, 3119534853686181894, 4060285341757433066] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_0_8_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_8.r T3_0.l T4_8.r T5_8.l suffix465 = some suffix483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.l.v) T1_0.r T2_8.r T3_0.l T4_8.r T5_8.l ([0, 9, 1848299228340282190, 9, 9, 9, 1078869108710884794, 9, 9, 9, 2218113822538989686, 2217735710797370434, 2569200572470870022, 9, 1453160914257830718, 1551756673130272370, 2056326106761060830, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix483
  | decide +kernel

theorem ok_root_0_8_8_b27_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.l T3_0.l.l T4_8.r.l T5_8.r.l suffix484 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.l T3_0.l.l T4_8.r.l T5_8.r.l ([0, 2117987869897794326, 3062455438501430546, 9, 17, 9, 3278627731308356214, 9, 17, 1533108715406369914, 215, 9, 2179873130246896002, 9, 3206568384995505962, 9, 2432320377214846674, 2325400026829070686, 3544341307584344542, 2271040511253631942, 3143521129558480322, 2496589185500864542, 3535720333272965126, 9, 3305650278334673702, 215, 215, 1740116733094270234, 2504431860206065562, 2001711680582451566, 215, 9, 2702835808566514914] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_0_8_8_b27_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.l T3_0.l.l T4_8.r.l T5_8.r.r suffix517 = some suffix540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.l T3_0.l.l T4_8.r.l T5_8.r.r ([0, 17, 17, 215, 17, 17, 3661432761742772426, 17, 17, 4012715039807432658, 17, 17, 4120801031810409810, 17, 17, 215, 4436052685830843806, 3449765181143006114, 17, 215, 4526124249351809818, 3589376310399740146, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix540
  | decide +kernel

theorem ok_root_0_8_8_b27_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.l T3_0.l.l T4_8.r.r T5_8.r.l suffix540 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.l T3_0.l.l T4_8.r.r T5_8.r.l ([2468577992910837730] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_0_8_8_b27_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.l T3_0.l.l T4_8.r.r T5_8.r.r suffix541 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.l T3_0.l.l T4_8.r.r T5_8.r.r ([3134512482263018098] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_0_8_8_b27_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.l T3_0.l.r T4_8.r.l T5_8.r.l suffix542 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.l T3_0.l.r T4_8.r.l T5_8.r.l ([3702501219217199934] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_0_8_8_b27_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.l T3_0.l.r T4_8.r.l T5_8.r.r suffix543 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.l T3_0.l.r T4_8.r.l T5_8.r.r ([3652425451770766978] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_0_8_8_b27_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.l T3_0.l.r T4_8.r.r T5_8.r.l suffix544 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.l T3_0.l.r T4_8.r.r T5_8.r.l ([2738749534822139402] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_0_8_8_b27_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.l T3_0.l.r T4_8.r.r T5_8.r.r suffix545 = some suffix546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.l T3_0.l.r T4_8.r.r T5_8.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix546
  | decide +kernel

theorem ok_root_0_8_8_b27_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.r T3_0.l.l T4_8.r.l T5_8.r.l suffix546 = some suffix579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.r T3_0.l.l T4_8.r.l T5_8.r.l ([0, 889726668914894330, 215, 9, 1244108715474074490, 9, 2315659706723137906, 9, 1667574056860829842, 232825001678538602, 7450428210285466, 9, 285883386974874894, 9, 917010298155386978, 9, 853327675779787306, 1097094862560904298, 215, 1150690041460053626, 215, 1443827675446682350, 215, 9, 215, 413153979604493834, 215, 529746888397793234, 223, 854409642466591866, 215, 9, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix579
  | decide +kernel

theorem ok_root_0_8_8_b27_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.r T3_0.l.l T4_8.r.l T5_8.r.r suffix579 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.r T3_0.l.l T4_8.r.l T5_8.r.r ([0, 215, 3652917832475619326, 2531135358193659902, 17, 3332817663015787598, 4210870819224633174, 2810252346789686582, 17, 1677291912214237182, 2901761583441629182, 1649717556897361918, 2694266967973261310, 2100700534639954922, 3234851175198326646, 1748430624921808894, 2955176065202671614, 215, 4103330854785363966, 215, 3625738961983623166, 215, 4607434241791004198, 215, 3985692251414793894, 215, 3208138496697331710, 223, 2919557132197613566, 215, 3725840291109937046, 215, 3288521821231476734] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_0_8_8_b27_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.r T3_0.l.l T4_8.r.r T5_8.r.l suffix612 = some suffix613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.r T3_0.l.l T4_8.r.r T5_8.r.l ([1685808606803024498] ++ tail) = some tail from by
      intro tail
      rfl) suffix613
  | decide +kernel

theorem ok_root_0_8_8_b27_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.r T3_0.l.l T4_8.r.r T5_8.r.r suffix613 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.r T3_0.l.l T4_8.r.r T5_8.r.r ([2738194933923127294] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_0_8_8_b27_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.r T3_0.l.r T4_8.r.l T5_8.r.l suffix614 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.r T3_0.l.r T4_8.r.l T5_8.r.l ([0, 9, 2100507511918457930, 9, 9, 13, 9, 9, 9, 13, 9, 9, 9, 13, 9, 2380021312072253934, 9, 2991376311422670614, 9, 2623224170216091830, 9, 9, 9, 1633249764708455522, 9, 1515576637429720690, 13, 13, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_0_8_8_b27_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.r T3_0.l.r T4_8.r.l T5_8.r.r suffix644 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.r T3_0.l.r T4_8.r.l T5_8.r.r ([0, 3297430981072918562, 4382006987164638366, 3080467672021256770, 17, 3332668611615602570, 13, 2144918495264721926, 3405042390496423934, 13, 3959530495116072242, 4607574451699399370, 4003705046156990870, 4111792526047071238, 3725734740804424542, 3877604338586002610, 4237892800670919074, 2605341187601741834, 13, 2505320814847912658, 3985962813191098366, 2712750280422631298, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_0_8_8_b27_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.r T3_0.l.r T4_8.r.r T5_8.r.l suffix667 = some suffix683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_8.r.r T3_0.l.r T4_8.r.r T5_8.r.l ([0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix683
  | decide +kernel

theorem ok_root_0_8_8_b27_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.r T3_0.l.r T4_8.r.r T5_8.r.r suffix683 = some suffix684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_8.r.r T3_0.l.r T4_8.r.r T5_8.r.r ([3080494232819264330] ++ tail) = some tail from by
      intro tail
      rfl) suffix684
  | decide +kernel

theorem ok_root_0_8_8_b27_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.l T3_0.l.l T4_8.r.l T5_8.r.l suffix684 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.l T3_0.l.l T4_8.r.l T5_8.r.l ([0, 2514832905089425414, 3707139654668693510, 2460429439222633038, 3315150702614991914, 2604992338624937990, 3432889684594360326, 2586582601620807910, 3535703656014401798, 1974910706697519366, 215, 1947493692768506798, 2739270045774386666, 2209088644459470854, 215, 2145669260537553438, 2973386454355022526, 2641197585684045830, 3590736428357324806, 5, 5, 1, 3370305538273812486, 2712956207367090182, 3581311483965329414, 2218307624146808838, 219, 5, 2901861469874295994, 2389391122085011462, 3145538634109140998, 2326024613857685678, 3252957506422689918] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_0_8_8_b27_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.l T3_0.l.l T4_8.r.l T5_8.r.r suffix717 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.l T3_0.l.l T4_8.r.l T5_8.r.r ([0, 4562154804139234770, 4607278193153870394, 3976687007585155130, 4607269450324533966, 4057751440445101490, 215, 4607541650264714318, 3877686894628182650, 4291938361528802702, 215, 4607602785375013258, 4093780039937251098, 4354988391647169290, 4607745203314062362, 4121180685299979986, 21, 4553183202386572134, 219, 4607990517321714362, 3806359384775202962, 4607384261623069886, 4608236792663441926, 21, 4607402173729420442, 4607436609175861706] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_0_8_8_b27_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.l T3_0.l.l T4_8.r.r T5_8.r.l suffix743 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.l T3_0.l.l T4_8.r.r T5_8.r.l ([2874592821866665570] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_0_8_8_b27_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.l T3_0.l.l T4_8.r.r T5_8.r.r suffix744 = some suffix745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.l T3_0.l.l T4_8.r.r T5_8.r.r ([3697937871227853282] ++ tail) = some tail from by
      intro tail
      rfl) suffix745
  | decide +kernel

theorem ok_root_0_8_8_b27_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.l T3_0.l.r T4_8.r.l T5_8.r.l suffix745 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.l T3_0.l.r T4_8.r.l T5_8.r.l ([3370172657195122694] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_0_8_8_b27_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.l T3_0.l.r T4_8.r.l T5_8.r.r suffix746 = some suffix747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.l T3_0.l.r T4_8.r.l T5_8.r.r ([4607558403766289150] ++ tail) = some tail from by
      intro tail
      rfl) suffix747
  | decide +kernel

theorem ok_root_0_8_8_b27_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.l T3_0.l.r T4_8.r.r T5_8.r.l suffix747 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.l T3_0.l.r T4_8.r.r T5_8.r.l ([3090558406345225222] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_0_8_8_b27_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.l T3_0.l.r T4_8.r.r T5_8.r.r suffix748 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.l.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.l T3_0.l.r T4_8.r.r T5_8.r.r ([3976685587381630610] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_0_8_8_b27_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.r T3_0.l.l T4_8.r.l T5_8.r.l suffix749 = some suffix782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.r T3_0.l.l T4_8.r.l T5_8.r.l ([0, 1326989893386445486, 215, 1353537034702664994, 223, 1660194280844378422, 215, 1632742215687242630, 223, 629516204135498866, 223, 737079889081743002, 223, 1061747041197138662, 223, 1088298709408892146, 223, 1570395740273934566, 219, 1578910835060044734, 227, 1903520911212560390, 219, 1831085600712610326, 227, 872913254929965766, 227, 962427314044941642, 223, 1282590883712926006, 227, 1291119305782551446, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix782
  | decide +kernel

theorem ok_root_0_8_8_b27_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.r T3_0.l.l T4_8.r.l T5_8.r.r suffix782 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.r T3_0.l.l T4_8.r.l T5_8.r.r ([0, 215, 4337852699075415710, 223, 4031124904505778174, 215, 4607997741508176850, 215, 4535131843725577790, 223, 231, 223, 223, 215, 215, 215, 215, 219, 4419318101147299022, 227, 4589633410368086014, 219, 219, 227, 4607726394540932142, 227, 231, 223, 227, 219, 219, 223, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_0_8_8_b27_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.r T3_0.l.l T4_8.r.r T5_8.r.l suffix815 = some suffix844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.r T3_0.l.l T4_8.r.r T5_8.r.l ([0, 5, 2028197776805861770, 5, 9, 2154069817135486810, 9, 5, 862750176895531074, 1353185173239241466, 5, 9, 1416200057795107074, 9, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1740697043111778194, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix844
  | decide +kernel

theorem ok_root_0_8_8_b27_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.r T3_0.l.l T4_8.r.r T5_8.r.r suffix844 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.l.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.r T3_0.l.l T4_8.r.r T5_8.r.r ([0, 2775166427731074190, 3616644674082717694, 5, 3116956180480531250, 3868599700928609870, 2792916986894490474, 17, 2154201357517594182, 2955432891284750334, 5, 5, 223, 3315315966518894590, 2270987205335850166, 3071902294703366142, 5, 5, 5, 3180613599928260946, 4175047193633234294, 5, 5, 2379706940189056118, 3207753561102393342, 5, 5, 223, 3689247132075696054, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_0_8_8_b27_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.r T3_0.l.r T4_8.r.l T5_8.r.l suffix875 = some suffix906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.r T3_0.l.r T4_8.r.l T5_8.r.l ([0, 1930357129741598734, 2641520863864168454, 9, 235, 9, 2758579046264422406, 9, 2650009480353423678, 1408431527110812078, 1867780207858786734, 9, 223, 13, 13, 9, 9, 2155581417623453702, 2767806912079781894, 2047231616590741702, 4609510505819050142, 2830786663157350406, 9, 2812403310321901574, 1615742554742185990, 2192176355891216390, 1570280549251621430, 227, 2444109525145165830, 9, 2290600707149087006] ++ tail) = some tail from by
      intro tail
      rfl) suffix906
  | decide +kernel

theorem ok_root_0_8_8_b27_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.r T3_0.l.r T4_8.r.l T5_8.r.r suffix906 = some suffix937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.r T3_0.l.r T4_8.r.l T5_8.r.r ([0, 215, 4608085179103086778, 215, 4607250409703008994, 4176376462027853830, 21, 4346357442983518526, 4607373005795428322, 215, 4059493692148587154, 215, 4607653419101261510, 13, 13, 3154314150414140626, 4355820872946162194, 219, 21, 227, 4607813789119236314, 3870616395526864902, 4176043838653112326, 219, 4609205757180754114, 227, 231, 3434548877157790006, 4330035125740320226, 3744646590831714494, 4608423249727555514] ++ tail) = some tail from by
      intro tail
      rfl) suffix937
  | decide +kernel

theorem ok_root_0_8_8_b27_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.r T3_0.l.r T4_8.r.r T5_8.r.l suffix937 = some suffix968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_8.r.r T3_0.l.r T4_8.r.r T5_8.r.l ([0, 9, 2352306820116976946, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2577742223190266766, 9, 5, 9, 2712902498943967726, 9, 9, 9, 1965867756134495546, 9, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix968
  | decide +kernel

theorem ok_root_0_8_8_b27_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.r T3_0.l.r T4_8.r.r T5_8.r.r suffix968 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_8.r.r.v).add T3_0.l.r.v).add T4_8.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_8.r.r T3_0.l.r T4_8.r.r T5_8.r.r ([0, 3526326011115772010, 3967678446440664002, 3098598820791982602, 17, 3733490924371862826, 4057749992681171306, 9, 17, 223, 3931648833360953254, 2450730779869715394, 3386714180886462246, 2883356230365480810, 4120799279530667062, 9, 3508310838594174102, 3761032586311243330, 4463074895001606866, 5, 3913636114560244658, 4040149613629223574, 4553146355426805722, 3625537638653531578, 3976686101632563546, 227, 235, 2640387911022811634, 3490789819703893358, 4608550808123610762, 4607434802278419018, 2937295350245005218, 3958671248082648002] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_0_8_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_8.r.v).add T3_0.l.v).add T4_8.r.v).add T5_8.r.v) T1_0.r T2_8.r T3_0.l T4_8.r T5_8.r suffix483 = some suffix1001 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.r T2_8.r T3_0.l T4_8.r T5_8.r suffix484 = some suffix1001
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix684)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix546)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix542)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix540)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix517)
            · exact ok_root_0_8_8_b27_b0
            · exact ok_root_0_8_8_b27_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix541)
            · exact ok_root_0_8_8_b27_b2
            · exact ok_root_0_8_8_b27_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix544)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix543)
            · exact ok_root_0_8_8_b27_b4
            · exact ok_root_0_8_8_b27_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix545)
            · exact ok_root_0_8_8_b27_b6
            · exact ok_root_0_8_8_b27_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix614)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix612)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix579)
            · exact ok_root_0_8_8_b27_b8
            · exact ok_root_0_8_8_b27_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix613)
            · exact ok_root_0_8_8_b27_b10
            · exact ok_root_0_8_8_b27_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix667)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix644)
            · exact ok_root_0_8_8_b27_b12
            · exact ok_root_0_8_8_b27_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix683)
            · exact ok_root_0_8_8_b27_b14
            · exact ok_root_0_8_8_b27_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix749)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix745)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix743)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix717)
            · exact ok_root_0_8_8_b27_b16
            · exact ok_root_0_8_8_b27_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix744)
            · exact ok_root_0_8_8_b27_b18
            · exact ok_root_0_8_8_b27_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix747)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix746)
            · exact ok_root_0_8_8_b27_b20
            · exact ok_root_0_8_8_b27_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix748)
            · exact ok_root_0_8_8_b27_b22
            · exact ok_root_0_8_8_b27_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix875)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix815)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix782)
            · exact ok_root_0_8_8_b27_b24
            · exact ok_root_0_8_8_b27_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix844)
            · exact ok_root_0_8_8_b27_b26
            · exact ok_root_0_8_8_b27_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix937)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix906)
            · exact ok_root_0_8_8_b27_b28
            · exact ok_root_0_8_8_b27_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix968)
            · exact ok_root_0_8_8_b27_b30
            · exact ok_root_0_8_8_b27_b31


end MUB6Joint.Seed0Native.Slab00_08
