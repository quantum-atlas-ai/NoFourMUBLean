import MUB6Joint.FirstArithmetic.Parts.Slab00_11.Part005

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_9_2_6 : run_root_9_2 T5_6 suffix5391 = some suffix5391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5391
  | decide +kernel

theorem ok_root_9_2_7 : run_root_9_2 T5_7 suffix5391 = some suffix5392 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5392
  | decide +kernel

theorem ok_root_9_2_8 : run_root_9_2 T5_8 suffix5392 = some suffix5526 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_8 ([0, 9, 2559886953229625322, 9, 2812317385399477970, 0, 9, 9, 2523497928763672754, 13, 2820317690145564858, 3001512447135081930, 0, 9, 9, 9, 9, 2695047581169887210, 9, 3334523801582012042, 3162850548557137834, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 4050595167376525034, 4059153808837011330, 9, 4303165117265155426, 9, 9, 9, 9, 9, 9, 13, 1785725626844751650, 1849198113465124370, 9, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 2839638308502520678, 0, 2353504635192403322, 1794882359655696050, 2074764719199855826, 2137656827257203010, 9, 13, 0, 13, 13, 13, 2352844928484018034, 13, 13, 9, 2686559523200887370, 13, 13, 13, 2685495574867371970, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3227396476797911494, 0, 3038622545120510986, 2705127585946002506, 3102608233458184462, 9, 9, 9, 3573865398227043230, 3379656761037751270, 3962180680018825318, 3826892199509381126, 3407486663056140338, 3290138063356365018, 9, 3538547456950355674, 1490515250785853446, 657296706679463942, 1562711791936614406, 2120992586076661186, 1535621597700286018, 2076157461724980362, 13, 1435174932960108934, 1958334037406621702, 13, 2030173450010699410, 2463467433212535702, 13, 2461722855748069730, 2741323482961422362, 13, 621012960095494710, 13, 13, 1345511958486499726, 13, 1607626733250369098, 2416818740740098442, 2543015866423281898] ++ tail) = some tail from by
      intro tail
      rfl) suffix5526
  | decide +kernel

theorem ok_root_9_2_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.l T4_2.l T5_9.l suffix5527 = some suffix5528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.l T4_2.l T5_9.l ([1964831346177227098] ++ tail) = some tail from by
      intro tail
      rfl) suffix5528
  | decide +kernel

theorem ok_root_9_2_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.l T4_2.l T5_9.r suffix5528 = some suffix5528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5528
  | decide +kernel

theorem ok_root_9_2_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.l T4_2.r T5_9.l suffix5528 = some suffix5529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.l T4_2.r T5_9.l ([2055676591751616914] ++ tail) = some tail from by
      intro tail
      rfl) suffix5529
  | decide +kernel

theorem ok_root_9_2_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.l T4_2.r T5_9.r suffix5529 = some suffix5530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.l T4_2.r T5_9.r ([771895216117349566] ++ tail) = some tail from by
      intro tail
      rfl) suffix5530
  | decide +kernel

theorem ok_root_9_2_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.r T4_2.l T5_9.l suffix5530 = some suffix5530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.r T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5530
  | decide +kernel

theorem ok_root_9_2_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.r T4_2.l T5_9.r suffix5530 = some suffix5530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.r T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5530
  | decide +kernel

theorem ok_root_9_2_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.r T4_2.r T5_9.l suffix5530 = some suffix5530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.l T3_9.r T4_2.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5530
  | decide +kernel

theorem ok_root_9_2_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.r T4_2.r T5_9.r suffix5530 = some suffix5530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.l T3_9.r T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5530
  | decide +kernel

theorem ok_root_9_2_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.l T4_2.l T5_9.l suffix5530 = some suffix5535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.l T4_2.l T5_9.l ([0, 2126710570805176770, 1567780432155413274, 2495442790748842466, 2062657216144018186] ++ tail) = some tail from by
      intro tail
      rfl) suffix5535
  | decide +kernel

theorem ok_root_9_2_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.l T4_2.l T5_9.r suffix5535 = some suffix5535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5535
  | decide +kernel

theorem ok_root_9_2_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.l T4_2.r T5_9.l suffix5535 = some suffix5662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.l T4_2.r T5_9.l ([0, 9, 9, 3526643143341468098, 3170541774631475914, 3743448440994142466, 3724729977086302946, 2307342223390116146, 1631278954699930418, 2105923074845726942, 1965577558090619498, 9, 9, 9, 9, 0, 9, 3517319620012919830, 9, 3778906020247030610, 9, 9, 3769521190781954930, 17, 4273959215097449218, 3877607057844939554, 9, 9, 2936892310977022738, 2684365276654250922, 3270545212826765826, 3044714561093020474, 9, 2982121820852186518, 9, 3108859468161305646, 3161658876367588098, 2900326764022336322, 3733492814351223410, 3242600060451752634, 3396321045375978726, 3215860401167363422, 3617462992772795378, 3553902596393086222, 0, 3625405396747504678, 9, 3544340509703408458, 1, 1, 2368902119490104366, 2585074574616644630, 2071663934140361894, 1, 2910344945868926294, 1, 2639117762598660962, 1, 2864297425896770314, 2531030847640152938, 1, 3422744208008187494, 1, 0, 9, 3905709599607466482, 9, 9, 9, 4391729249873758602, 4472231067443440242, 4563564380216784890, 4608208752841504946, 9, 9, 9, 9, 3460535320253958162, 31, 3709129290067457530, 3546788262242629274, 9, 9, 9, 9, 3, 3, 4338797883940091362, 27, 3744174273286081146, 3707767252857236338, 9, 3897682632148396490, 0, 3851270468224146154, 3715740043600026686, 5, 9, 9, 4102786210218363642, 3715476453697002338, 4607786248419662242, 4409328432849091242, 4103542673798196302, 1, 4248312251681655586, 4275060878504627246, 2928138484277009010, 2252343170459237346, 3028671819390384042, 5, 3073225571911003098, 2784783977857813814, 3263176092624570954, 3010930172249750402, 11, 2819260463315049226, 11, 11, 3617259836525522102, 3450098824602144406, 3843366517218347746, 3716975044265729142, 2875129744504834754, 2568392388634659982, 3082769547588225538, 2848379713228327882] ++ tail) = some tail from by
      intro tail
      rfl) suffix5662
  | decide +kernel

theorem ok_root_9_2_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.l T4_2.r T5_9.r suffix5662 = some suffix5668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.l T4_2.r T5_9.r ([0, 428377869362658886, 1006318963866467614, 1594281948869754014, 1810963426554412430, 2361787990498201342] ++ tail) = some tail from by
      intro tail
      rfl) suffix5668
  | decide +kernel

theorem ok_root_9_2_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.r T4_2.l T5_9.l suffix5668 = some suffix5668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.r T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5668
  | decide +kernel

theorem ok_root_9_2_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.r T4_2.l T5_9.r suffix5668 = some suffix5668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.r T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5668
  | decide +kernel

theorem ok_root_9_2_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.r T4_2.r T5_9.l suffix5668 = some suffix5669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_11.r T3_9.r T4_2.r T5_9.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5669
  | decide +kernel

theorem ok_root_9_2_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.r T4_2.r T5_9.r suffix5669 = some suffix5669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_11.r.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_11.r T3_9.r T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5669
  | decide +kernel

theorem ok_root_9_2_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.l T4_2.l T5_9.l suffix5669 = some suffix5670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.l T4_2.l T5_9.l ([222914983798565274] ++ tail) = some tail from by
      intro tail
      rfl) suffix5670
  | decide +kernel

theorem ok_root_9_2_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.l T4_2.l T5_9.r suffix5670 = some suffix5670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5670
  | decide +kernel

theorem ok_root_9_2_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.l T4_2.r T5_9.l suffix5670 = some suffix5671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.l T4_2.r T5_9.l ([7840828255873554] ++ tail) = some tail from by
      intro tail
      rfl) suffix5671
  | decide +kernel

theorem ok_root_9_2_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.l T4_2.r T5_9.r suffix5671 = some suffix5672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.l T4_2.r T5_9.r ([7461588184140570] ++ tail) = some tail from by
      intro tail
      rfl) suffix5672
  | decide +kernel

theorem ok_root_9_2_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.r T4_2.l T5_9.l suffix5672 = some suffix5672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.r T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5672
  | decide +kernel

theorem ok_root_9_2_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.r T4_2.l T5_9.r suffix5672 = some suffix5672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.r T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5672
  | decide +kernel

theorem ok_root_9_2_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.r T4_2.r T5_9.l suffix5672 = some suffix5673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.l T3_9.r T4_2.r T5_9.l ([1328014977534823394] ++ tail) = some tail from by
      intro tail
      rfl) suffix5673
  | decide +kernel

theorem ok_root_9_2_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.r T4_2.r T5_9.r suffix5673 = some suffix5673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.l T3_9.r T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5673
  | decide +kernel

theorem ok_root_9_2_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.l T4_2.l T5_9.l suffix5673 = some suffix5683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.l T4_2.l T5_9.l ([0, 13, 429262530740185706, 13, 13, 933080749263923858, 13, 13, 13, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5683
  | decide +kernel

theorem ok_root_9_2_9_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.l T4_2.l T5_9.r suffix5683 = some suffix5684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.l T4_2.l T5_9.r ([6011328555174762] ++ tail) = some tail from by
      intro tail
      rfl) suffix5684
  | decide +kernel

theorem ok_root_9_2_9_b26_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_2.r.l T5_9.l.l suffix5685 = some suffix5686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_2.r.l T5_9.l.l ([115602648348703182] ++ tail) = some tail from by
      intro tail
      rfl) suffix5686
  | decide +kernel

theorem ok_root_9_2_9_b26_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_2.r.l T5_9.l.r suffix5686 = some suffix5687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_2.r.l T5_9.l.r ([6513263075306082] ++ tail) = some tail from by
      intro tail
      rfl) suffix5687
  | decide +kernel

theorem ok_root_9_2_9_b26_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_2.r.r T5_9.l.l suffix5687 = some suffix5709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_2.r.r T5_9.l.l ([0, 9, 288008919056274906, 9, 1606842613715268874, 566511142768211394, 2031120537438057126, 1490389352293856266, 9, 1867765295740234194, 9, 9, 21, 21, 8768636868092646, 8170137931662578, 900717487672570406, 324256563881038558, 702560636015576866, 8918255505025042, 1427638849364403610, 945753552044426810] ++ tail) = some tail from by
      intro tail
      rfl) suffix5709
  | decide +kernel

theorem ok_root_9_2_9_b26_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_2.r.r T5_9.l.r suffix5709 = some suffix5710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.l T4_2.r.r T5_9.l.r ([7699519872866722] ++ tail) = some tail from by
      intro tail
      rfl) suffix5710
  | decide +kernel

theorem ok_root_9_2_9_b26_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_2.r.l T5_9.l.l suffix5710 = some suffix5711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_2.r.l T5_9.l.l ([1561187304630717074] ++ tail) = some tail from by
      intro tail
      rfl) suffix5711
  | decide +kernel

theorem ok_root_9_2_9_b26_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_2.r.l T5_9.l.r suffix5711 = some suffix5712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_2.r.l T5_9.l.r ([592939841744833718] ++ tail) = some tail from by
      intro tail
      rfl) suffix5712
  | decide +kernel

theorem ok_root_9_2_9_b26_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_2.r.r T5_9.l.l suffix5712 = some suffix5713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_2.r.r T5_9.l.l ([1822883411482773962] ++ tail) = some tail from by
      intro tail
      rfl) suffix5713
  | decide +kernel

theorem ok_root_9_2_9_b26_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_2.r.r T5_9.l.r suffix5713 = some suffix5714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.l T3_9.l.r T4_2.r.r T5_9.l.r ([972028210934303706] ++ tail) = some tail from by
      intro tail
      rfl) suffix5714
  | decide +kernel

theorem ok_root_9_2_9_b26_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_2.r.l T5_9.l.l suffix5714 = some suffix5747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_2.r.l T5_9.l.l ([0, 13, 1613256234098231858, 7, 19, 13, 1946940420291537942, 2398030311814720322, 1992363443895127126, 13, 1991118798389332538, 3, 3, 13, 13, 2757658721450576738, 2442041709959580710, 13, 13, 637413276570781282, 96708642746746682, 13, 13, 13, 664575611235568178, 13, 13, 13, 636841530587375534, 13, 13, 13, 1226857061914126914] ++ tail) = some tail from by
      intro tail
      rfl) suffix5747
  | decide +kernel

theorem ok_root_9_2_9_b26_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_2.r.l T5_9.l.r suffix5747 = some suffix5780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_2.r.l T5_9.l.r ([0, 1252739565741796050, 21, 852042343940360786, 14100134802197418, 1631477340373863582, 1, 1487661218777410910, 834419370818825902, 1711649331122727626, 1360157454207052658, 1594415003205782090, 1139419310845094690, 2009309118398131326, 1, 2063387497841700110, 1585698074407726630, 21, 21, 6495474901272602, 21, 21, 21, 96928544467692306, 21, 807129494083684746, 21, 320929850504202346, 5629223458916650, 13, 21, 798768807011420930, 249136138769771506] ++ tail) = some tail from by
      intro tail
      rfl) suffix5780
  | decide +kernel

theorem ok_root_9_2_9_b26_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_2.r.r T5_9.l.l suffix5780 = some suffix5813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_2.r.r T5_9.l.l ([0, 7, 19, 2570972105252270558, 1574775495260632382, 2056859619017938826, 339, 2903939753766922082, 1791344186729428862, 3, 3, 7, 3, 7, 7, 7, 7, 8294326684475854, 19, 909724841705697350, 99076668705796326, 639511091325077282, 19, 1598775746831574306, 788128345810797698, 7, 3, 19, 3, 7, 7, 7, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix5813
  | decide +kernel

theorem ok_root_9_2_9_b26_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_2.r.r T5_9.l.r suffix5813 = some suffix5846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.l T4_2.r.r T5_9.l.r ([0, 11, 6283221276531026, 27, 854251237527254706, 11, 11, 31, 1017431654546709354, 3, 11, 3, 11, 11, 11, 11, 11, 19, 21, 8397608644580246, 8019290937972082, 19, 7550030544349666, 8543411917236118, 7711765202455130, 3, 11, 3, 19, 11, 11, 19, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix5846
  | decide +kernel

theorem ok_root_9_2_9_b26_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_2.r.l T5_9.l.l suffix5846 = some suffix5847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_2.r.l T5_9.l.l ([1894058308194806570] ++ tail) = some tail from by
      intro tail
      rfl) suffix5847
  | decide +kernel

theorem ok_root_9_2_9_b26_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_2.r.l T5_9.l.r suffix5847 = some suffix5848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_2.r.l T5_9.l.r ([961514118443355598] ++ tail) = some tail from by
      intro tail
      rfl) suffix5848
  | decide +kernel

theorem ok_root_9_2_9_b26_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_2.r.r T5_9.l.l suffix5848 = some suffix5876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_2.r.r T5_9.l.l ([0, 9, 9, 9, 9, 3173061803237436274, 3028735551878753390, 9, 7, 9, 9, 9, 1886303727503108770, 1336917469781134298, 2193171938142832826, 1742891011511536010, 9, 9, 9, 9, 2228181904493468506, 1705654645663718646, 2571193055203166482, 7, 2660390631062903910, 2426124371501718894, 9, 2660825165789711322] ++ tail) = some tail from by
      intro tail
      rfl) suffix5876
  | decide +kernel

theorem ok_root_9_2_9_b26_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_2.r.r T5_9.l.r suffix5876 = some suffix5909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_11.r.r T3_9.l.r T4_2.r.r T5_9.l.r ([0, 2380612780615675070, 1957221621904911918, 2597453043597478722, 2228250001201745014, 9, 1, 9, 9, 2803309331445247430, 2451782299970506678, 31, 11, 9, 1, 9, 3029288614817705350, 485869253402144182, 8205883579674142, 1202458876107033210, 603479911279258490, 1768928481825881518, 1246598946110611246, 9, 1571499087316307302, 19, 11, 19, 11, 2083789338839449310, 1651338187354005502, 2372656276389801214, 1940451312211599014] ++ tail) = some tail from by
      intro tail
      rfl) suffix5909
  | decide +kernel

theorem ok_root_9_2_9_b26_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_2.r.l T5_9.l.l suffix5909 = some suffix5910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_2.r.l T5_9.l.l ([7480842572195666] ++ tail) = some tail from by
      intro tail
      rfl) suffix5910
  | decide +kernel

theorem ok_root_9_2_9_b26_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_2.r.l T5_9.l.r suffix5910 = some suffix5911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_2.r.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5911
  | decide +kernel

theorem ok_root_9_2_9_b26_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_2.r.r T5_9.l.l suffix5911 = some suffix5912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_2.r.r T5_9.l.l ([8293819634754994] ++ tail) = some tail from by
      intro tail
      rfl) suffix5912
  | decide +kernel

theorem ok_root_9_2_9_b26_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_2.r.r T5_9.l.r suffix5912 = some suffix5913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.l T4_2.r.r T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5913
  | decide +kernel

theorem ok_root_9_2_9_b26_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_2.r.l T5_9.l.l suffix5913 = some suffix5914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_2.r.l T5_9.l.l ([80387490520091194] ++ tail) = some tail from by
      intro tail
      rfl) suffix5914
  | decide +kernel

theorem ok_root_9_2_9_b26_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_2.r.l T5_9.l.r suffix5914 = some suffix5915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_2.r.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5915
  | decide +kernel

theorem ok_root_9_2_9_b26_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_2.r.r T5_9.l.l suffix5915 = some suffix5916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_2.r.r T5_9.l.l ([333265449550383394] ++ tail) = some tail from by
      intro tail
      rfl) suffix5916
  | decide +kernel

theorem ok_root_9_2_9_b26_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_2.r.r T5_9.l.r suffix5916 = some suffix5917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.l T3_9.l.r T4_2.r.r T5_9.l.r ([8680113019243122] ++ tail) = some tail from by
      intro tail
      rfl) suffix5917
  | decide +kernel

theorem ok_root_9_2_9_b26_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_2.r.l T5_9.l.l suffix5917 = some suffix5918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_2.r.l T5_9.l.l ([394342042062071546] ++ tail) = some tail from by
      intro tail
      rfl) suffix5918
  | decide +kernel

theorem ok_root_9_2_9_b26_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_2.r.l T5_9.l.r suffix5918 = some suffix5919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_2.r.l T5_9.l.r ([6838341997693146] ++ tail) = some tail from by
      intro tail
      rfl) suffix5919
  | decide +kernel

theorem ok_root_9_2_9_b26_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_2.r.r T5_9.l.l suffix5919 = some suffix5946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_2.r.r T5_9.l.l ([0, 8144141248979742, 7805229800514714, 108084418218770542, 8582859492090470, 8725026179810698, 8232084495509170, 684545255556793362, 171134778062832826, 7735655809532526, 7374638147675186, 350786552138047494, 8248917526167934, 8400215225861450, 7858731838097066, 648516810917839662, 19, 21, 21, 21, 13, 21, 8178609020207750, 13, 7915477382333938, 8988166897722022, 8556935102121002] ++ tail) = some tail from by
      intro tail
      rfl) suffix5946
  | decide +kernel

theorem ok_root_9_2_9_b26_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_2.r.r T5_9.l.r suffix5946 = some suffix5972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.l T4_2.r.r T5_9.l.r ([0, 21, 21, 21, 21, 21, 21, 8670785567155674, 21, 7154439532365194, 21, 7883673557599110, 21, 7515297873110946, 21, 19, 19, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5972
  | decide +kernel

theorem ok_root_9_2_9_b26_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_2.r.l T5_9.l.l suffix5972 = some suffix5973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_2.r.l T5_9.l.l ([674374458702379530] ++ tail) = some tail from by
      intro tail
      rfl) suffix5973
  | decide +kernel

theorem ok_root_9_2_9_b26_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_2.r.l T5_9.l.r suffix5973 = some suffix5974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_2.r.l T5_9.l.r ([7674116200033154] ++ tail) = some tail from by
      intro tail
      rfl) suffix5974
  | decide +kernel

theorem ok_root_9_2_9_b26_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_2.r.r T5_9.l.l suffix5974 = some suffix6001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_2.r.r T5_9.l.l ([0, 540431453751474402, 8892280107714978, 17, 792631680419252138, 1274518243704585146, 774618702430919814, 17, 1373596237723535914, 711278466867444050, 80624985806633546, 1328560413840025362, 19, 1634287304887507922, 1201889007244418214, 1932042883348208154, 1535726030433254098, 21, 17, 13, 17, 13, 8320389215123450, 17, 108084916022339146, 13, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6001
  | decide +kernel

theorem ok_root_9_2_9_b26_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_2.r.r T5_9.l.r suffix6001 = some suffix6033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_11.r.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_11.r.r T3_9.l.r T4_2.r.r T5_9.l.r ([0, 8381703438813690, 21, 315249999919056986, 21, 189150742534536566, 21, 972775759444994754, 540430066615962474, 8047907362937514, 7717633303702234, 19, 19, 665907909623815598, 17363183891128038, 1080862356651408298, 549437446300753046, 21, 21, 21, 21, 21, 17, 21, 21, 21, 8671266728421146, 21, 8478855866505962, 21, 297236108449610106, 8856044357896706] ++ tail) = some tail from by
      intro tail
      rfl) suffix6033
  | decide +kernel

theorem ok_root_9_2_9_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.l T4_2.r T5_9.l suffix5684 = some suffix6033 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.r T2_11.r T3_9.l T4_2.r T5_9.l suffix5685 = some suffix6033
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix5909)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5714)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5710)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5687)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5686)
            · exact ok_root_9_2_9_b26_b0
            · exact ok_root_9_2_9_b26_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5709)
            · exact ok_root_9_2_9_b26_b2
            · exact ok_root_9_2_9_b26_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5712)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5711)
            · exact ok_root_9_2_9_b26_b4
            · exact ok_root_9_2_9_b26_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5713)
            · exact ok_root_9_2_9_b26_b6
            · exact ok_root_9_2_9_b26_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5846)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5780)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5747)
            · exact ok_root_9_2_9_b26_b8
            · exact ok_root_9_2_9_b26_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5813)
            · exact ok_root_9_2_9_b26_b10
            · exact ok_root_9_2_9_b26_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5848)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5847)
            · exact ok_root_9_2_9_b26_b12
            · exact ok_root_9_2_9_b26_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5876)
            · exact ok_root_9_2_9_b26_b14
            · exact ok_root_9_2_9_b26_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5917)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5913)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5911)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5910)
            · exact ok_root_9_2_9_b26_b16
            · exact ok_root_9_2_9_b26_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5912)
            · exact ok_root_9_2_9_b26_b18
            · exact ok_root_9_2_9_b26_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5915)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5914)
            · exact ok_root_9_2_9_b26_b20
            · exact ok_root_9_2_9_b26_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5916)
            · exact ok_root_9_2_9_b26_b22
            · exact ok_root_9_2_9_b26_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5972)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5919)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5918)
            · exact ok_root_9_2_9_b26_b24
            · exact ok_root_9_2_9_b26_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5946)
            · exact ok_root_9_2_9_b26_b26
            · exact ok_root_9_2_9_b26_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5974)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5973)
            · exact ok_root_9_2_9_b26_b28
            · exact ok_root_9_2_9_b26_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6001)
            · exact ok_root_9_2_9_b26_b30
            · exact ok_root_9_2_9_b26_b31

theorem ok_root_9_2_9_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.l T4_2.r T5_9.r suffix6033 = some suffix6106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.l T4_2.r T5_9.r ([0, 21, 7470083671661298, 8477226536873438, 5575896281599006, 0, 21, 277842987340265450, 6881251561361126, 107686517513649374, 4801200884554554, 21, 736058076280387626, 60755197663639922, 11, 1, 672682340479889406, 7239233894645566, 21, 21, 21, 21, 21, 21, 21, 7276055944705690, 21, 6212358748397350, 21, 11, 21, 6827342864182382, 6530494654820278, 0, 1, 1643027970881203782, 1, 11, 1, 1, 21, 8995715705744478, 21, 1, 954760827588013790, 7172343534309238, 1, 11, 8203904930074006, 1, 1391073490073874430, 1, 7733099171688278, 21, 21, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 8996489134054766, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6106
  | decide +kernel

theorem ok_root_9_2_9_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.r T4_2.l T5_9.l suffix6106 = some suffix6107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.r T4_2.l T5_9.l ([1660495650158795754] ++ tail) = some tail from by
      intro tail
      rfl) suffix6107
  | decide +kernel

theorem ok_root_9_2_9_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.r T4_2.l T5_9.r suffix6107 = some suffix6107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.r T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6107
  | decide +kernel

theorem ok_root_9_2_9_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.r T4_2.r T5_9.l suffix6107 = some suffix6121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_11.r T3_9.r T4_2.r T5_9.l ([0, 9, 9, 2381000525967358962, 1912643765496716750, 9, 2183373279494098174, 1292426431842913106, 720574368913345598, 1364027570009414782, 576002965425364510, 1598776892906208194, 999797546094836966, 1859985151619177894] ++ tail) = some tail from by
      intro tail
      rfl) suffix6121
  | decide +kernel

theorem ok_root_9_2_9_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.r T4_2.r T5_9.r suffix6121 = some suffix6125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_11.r.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_11.r T3_9.r T4_2.r T5_9.r ([0, 1454247004146388990, 414329028217748966, 8899028197625422] ++ tail) = some tail from by
      intro tail
      rfl) suffix6125
  | decide +kernel

theorem ok_root_9_2_9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_11.v).add T3_9.v).add T4_2.v).add T5_9.v) T1_0 T2_11 T3_9 T4_2 T5_9 suffix5526 = some suffix6125 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_0 T2_11 T3_9 T4_2 T5_9 suffix5527 = some suffix6125
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix5669)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5530)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5530)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5528)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5528)
            · exact ok_root_9_2_9_b0
            · exact ok_root_9_2_9_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5529)
            · exact ok_root_9_2_9_b2
            · exact ok_root_9_2_9_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5530)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5530)
            · exact ok_root_9_2_9_b4
            · exact ok_root_9_2_9_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5530)
            · exact ok_root_9_2_9_b6
            · exact ok_root_9_2_9_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5668)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5535)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5535)
            · exact ok_root_9_2_9_b8
            · exact ok_root_9_2_9_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5662)
            · exact ok_root_9_2_9_b10
            · exact ok_root_9_2_9_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5668)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5668)
            · exact ok_root_9_2_9_b12
            · exact ok_root_9_2_9_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5669)
            · exact ok_root_9_2_9_b14
            · exact ok_root_9_2_9_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5673)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5672)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5670)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5670)
            · exact ok_root_9_2_9_b16
            · exact ok_root_9_2_9_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5671)
            · exact ok_root_9_2_9_b18
            · exact ok_root_9_2_9_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5672)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5672)
            · exact ok_root_9_2_9_b20
            · exact ok_root_9_2_9_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5673)
            · exact ok_root_9_2_9_b22
            · exact ok_root_9_2_9_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6106)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5684)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5683)
            · exact ok_root_9_2_9_b24
            · exact ok_root_9_2_9_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6033)
            · exact ok_root_9_2_9_b26
            · exact ok_root_9_2_9_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6107)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6107)
            · exact ok_root_9_2_9_b28
            · exact ok_root_9_2_9_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6121)
            · exact ok_root_9_2_9_b30
            · exact ok_root_9_2_9_b31


end MUB6Joint.Seed0Native.Slab00_11
