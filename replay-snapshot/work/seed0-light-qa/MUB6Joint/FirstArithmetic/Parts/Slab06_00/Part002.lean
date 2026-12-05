import MUB6Joint.FirstArithmetic.Parts.Slab06_00.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_4_3_4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_0.r T3_4.l T4_3.l T5_4.l suffix2130 = some suffix2135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_0.r T3_4.l T4_3.l T5_4.l ([0, 5, 5, 21, 4229519530608565782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2135
  | decide +kernel

theorem ok_root_4_3_4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_0.r T3_4.l T4_3.l T5_4.r suffix2135 = some suffix2181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_0.r T3_4.l T4_3.l T5_4.r ([0, 4609698563188997270, 4159663600787794322, 4186069687165001342, 3690981376688065298, 4608617644626773978, 4609170961221321678, 21, 3932926711073049242, 0, 4527054915293421214, 4608268864068304254, 4454873677464936414, 4238955981856411214, 4184904480375971622, 4383106354802704070, 4607653233052163462, 21, 4607574720069994874, 21, 4607468376499473694, 4598180433145273670, 4607389633101278114, 4318957540060719482, 0, 21, 4383374635275914138, 4086409738627959226, 21, 13, 13, 4095170647528910006, 13, 4481789723098676226, 13, 21, 4607794321610164098, 4608005084212536626, 21, 4418598589675121562, 13, 4607591599518345650, 4364757704685184898, 4463072376033675250, 4499215178723902978, 3590403839806423998] ++ tail) = some tail from by
      intro tail
      rfl) suffix2181
  | decide +kernel

theorem ok_root_4_3_4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_0.r T3_4.l T4_3.r T5_4.l suffix2181 = some suffix2188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_0.r T3_4.l T4_3.r T5_4.l ([0, 5, 5, 3582282458692851562, 5, 3010193012794857930, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2188
  | decide +kernel

theorem ok_root_4_3_4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_0.r T3_4.l T4_3.r T5_4.r suffix2188 = some suffix2380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_0.r T3_4.l T4_3.r T5_4.r ([0, 3502342268159793322, 4007813100039312578, 5, 2553275322590040590, 3574478891345031670, 2606615089171665014, 2975165905220147786, 3065953865238059018, 5, 1841205067143714098, 5, 2921017063415928194, 5, 0, 21, 5, 3682206191809220614, 3951197910753876562, 4608784479388023002, 5, 3146154137155015954, 21, 5, 5, 21, 1, 21, 4607849044119249198, 3144977089019842566, 4609749565628498290, 21, 2991827437145669638, 0, 21, 1, 1, 4609153498499565050, 4609566399447269982, 3272967333073096710, 1, 21, 3352809435856138518, 1, 21, 1, 4609568077688459834, 1, 4484202358667255814, 1, 21, 21, 1, 1, 2624248003372093446, 3557349524266618886, 3519038650137014278, 2929559099904991238, 2659634334013222918, 1, 0, 3536989778719284114, 1475, 5, 1459, 5, 3950801812595939674, 5, 5, 3289335676658523238, 3519062804512382038, 5, 1475, 5, 3608642512740162234, 5, 5, 4202252236283189234, 1451, 2748782728487900298, 1459, 21, 3824064199740347522, 5, 2874619352056648166, 3644131011438058034, 1455, 2469655771692930890, 1475, 3499866513320802386, 3526967121303860930, 5, 2649509391539729546, 0, 1463, 1463, 1463, 1463, 4050003810499123106, 3978183401735849330, 2992485954876576978, 2857668048147305070, 1455, 1463, 1463, 1463, 3707782920887662986, 3635927362111944658, 2749256167288043314, 2605378301925651794, 1451, 1463, 1463, 1463, 3851235142108037654, 3689457201508040710, 2739819093104754694, 1, 1455, 1463, 1463, 1463, 3518091674466444506, 3450739792627540662, 2541607675487158886, 2397738692100423686, 0, 5, 1795549761953076770, 5, 5, 5, 5, 5, 1714308703278077946, 5, 5, 5, 5, 1668807961830617798, 1488998227952636030, 5, 1007473707298349422, 5, 1956668730696691718, 5, 5, 1551652266367260026, 1088195453922742854, 5, 674251315744404174, 5, 1812526733493441246, 5, 5, 0, 1336943827331584710, 1071618339761967110, 468128069773849070, 17, 1966449170151641758, 1741612184846848006, 5, 1, 1300501068530062882, 468373373324390966, 494806104690136282, 8918894027133566, 1858195245187995010, 1606301520838923102, 5, 674703817048224238, 1498180893311418374, 1534279663636160518, 908605561356492806, 1, 1911887365259321350, 1, 1, 1, 908385599735496710, 1463, 494358019066429734, 458469787473502214, 1605607535728791678, 1569798322738757638, 908148225784746022, 989309397699600390, 3018927637566796710, 2668086327686529302, 5, 1957160401364893702] ++ tail) = some tail from by
      intro tail
      rfl) suffix2380
  | decide +kernel

theorem ok_root_4_3_4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_0.r T3_4.r T4_3.l T5_4.l suffix2380 = some suffix2380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.l T2_0.r T3_4.r T4_3.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2380
  | decide +kernel

theorem ok_root_4_3_4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_0.r T3_4.r T4_3.l T5_4.r suffix2380 = some suffix2380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.l T2_0.r T3_4.r T4_3.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2380
  | decide +kernel

theorem ok_root_4_3_4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_0.r T3_4.r T4_3.r T5_4.l suffix2380 = some suffix2380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.l T2_0.r T3_4.r T4_3.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2380
  | decide +kernel

theorem ok_root_4_3_4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_0.r T3_4.r T4_3.r T5_4.r suffix2380 = some suffix2381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.l T2_0.r T3_4.r T4_3.r T5_4.r ([2740856783190429702] ++ tail) = some tail from by
      intro tail
      rfl) suffix2381
  | decide +kernel

theorem ok_root_4_3_4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_0.l T3_4.l T4_3.l T5_4.l suffix2381 = some suffix2381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_0.l T3_4.l T4_3.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2381
  | decide +kernel

theorem ok_root_4_3_4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_0.l T3_4.l T4_3.l T5_4.r suffix2381 = some suffix2382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_0.l T3_4.l T4_3.l T5_4.r ([3933008929237893126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2382
  | decide +kernel

theorem ok_root_4_3_4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_0.l T3_4.l T4_3.r T5_4.l suffix2382 = some suffix2383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_0.l T3_4.l T4_3.r T5_4.l ([4050376533545554622] ++ tail) = some tail from by
      intro tail
      rfl) suffix2383
  | decide +kernel

theorem ok_root_4_3_4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_0.l T3_4.l T4_3.r T5_4.r suffix2383 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_0.l T3_4.l T4_3.r T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_0.l T3_4.r T4_3.l T5_4.l suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_0.l T3_4.r T4_3.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_0.l T3_4.r T4_3.l T5_4.r suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_0.l T3_4.r T4_3.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_0.l T3_4.r T4_3.r T5_4.l suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_0.l T3_4.r T4_3.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_0.l T3_4.r T4_3.r T5_4.r suffix2384 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_4.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_0.l T3_4.r T4_3.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_4_3_4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_0.r T3_4.l T4_3.l T5_4.l suffix2384 = some suffix2386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.l.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_0.r T3_4.l T4_3.l T5_4.l ([0, 3553347195486505186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2386
  | decide +kernel

theorem ok_root_4_3_4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_0.r T3_4.l T4_3.l T5_4.r suffix2386 = some suffix2423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.l.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_0.r T3_4.l T4_3.l T5_4.r ([0, 21, 3824692972657856518, 21, 0, 21, 21, 21, 21, 3922641480775739578, 4048742046903756578, 21, 21, 21, 21, 17, 3589375623366059082, 0, 4463073169383887542, 4427299218461290526, 4445057761464264930, 4589172571608766290, 4201864150725313794, 4363993363682988558, 3877605441947460706, 3967677211257823814, 21, 1, 21, 4120799163618890962, 3688454694825914918, 3580676029460508806, 21, 3571361225381490694, 21, 17, 3098703672922509318] ++ tail) = some tail from by
      intro tail
      rfl) suffix2423
  | decide +kernel

theorem ok_root_4_3_4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_0.r T3_4.l T4_3.r T5_4.l suffix2423 = some suffix2430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.l.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_0.r T3_4.l T4_3.r T5_4.l ([0, 3535985413004198366, 13, 3089557304564839570, 1992293078346330950, 2612096372562223694, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2430
  | decide +kernel

theorem ok_root_4_3_4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_0.r T3_4.l T4_3.r T5_4.r suffix2430 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.l.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_0.r T3_4.l T4_3.r T5_4.r ([0, 0, 21, 21, 21, 2604518349410942982, 2505817019847786502, 21, 21, 21, 13, 1, 0, 1, 1, 1, 1, 1, 1, 21, 1, 1, 1, 2380147427951673350, 1, 1, 1, 1, 0, 3670441426725495446, 1451, 2478118811167358982, 1471, 21, 21, 2720886331995955206, 2568278111793651718, 3440757515318699290, 1479, 2243707330792206726, 1475, 3323734251019682954, 3341792587045134966, 2540838743197188734, 2459879606100508694, 3188600693269913606, 2973113619391238150, 2298053715399467014, 2253378040760115206, 21, 2477911681915904006, 2406210071607910406, 3008412487451541998, 2936653874384076806, 2108625660735094790, 2064051063726178310, 17, 3008491540938579974, 2369526378776231942, 2297917075792199686, 0, 1451, 1, 1451, 1, 3243337899980668934, 1, 1, 1, 1451, 1451, 1451, 1451, 3323901256512413702, 3027305546243645446, 2334249046172106758, 2244511051396136966, 2811454361504608262, 1, 2217621681880416262, 1, 21, 1, 1, 1, 2739128486939897862, 2595430889709588486, 2037363425128947718, 2010579098345279494, 2837926230134489094, 1, 2235196293664882694, 1, 0, 1695416142695768206, 1686654950188310534, 13, 13, 2010193025079558150, 1983470150428237830, 13, 1434154588143993286, 1308317672485371910, 13, 916979502286504158, 1811920344241344758, 1740152831917686790, 13, 1227296868574601230, 13, 1785514067581550598, 13, 13, 13, 13, 1542258269956292614, 13, 13, 1821138253628293126, 13, 0, 1704844952437465094, 1, 1, 1, 1, 1, 1, 1, 1459, 1425771171766960134, 899132100435845126, 998281368681488390, 1740425175349829638, 1, 1281498084162772998, 1, 1, 1, 13, 1, 1, 1, 1, 1578480323055558662, 1, 1209537203465158662, 1, 1821357940941504518, 1, 1, 1, 2729989824250224646, 2442458226007252998, 2127453260063801350, 2010693474367602694, 2775316201707823110, 1, 13, 1, 2468622964169412614, 2343256094160343046, 1902106306687901702, 1911491291148746758, 2370145733856493574, 2136126104260722694, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_4_3_4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_0.r T3_4.r T4_3.l T5_4.l suffix2597 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.r.v).add T4_3.l.v).add T5_4.l.v) T1_6.r T2_0.r T3_4.r T4_3.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_4_3_4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_0.r T3_4.r T4_3.l T5_4.r suffix2597 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.r.v).add T4_3.l.v).add T5_4.r.v) T1_6.r T2_0.r T3_4.r T4_3.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_4_3_4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_0.r T3_4.r T4_3.r T5_4.l suffix2597 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.l.v) T1_6.r T2_0.r T3_4.r T4_3.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_4_3_4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_0.r T3_4.r T4_3.r T5_4.r suffix2597 = some suffix2598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_4.r.v).add T4_3.r.v).add T5_4.r.v) T1_6.r T2_0.r T3_4.r T4_3.r T5_4.r ([2433644643769008134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2598
  | decide +kernel

theorem ok_root_4_3_4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_4.v).add T4_3.v).add T5_4.v) T1_6 T2_0 T3_4 T4_3 T5_4 suffix2115 = some suffix2598 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_6 T2_0 T3_4 T4_3 T5_4 suffix2116 = some suffix2598
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2381)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2130)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2130)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2118)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2117)
            · exact ok_root_4_3_4_b0
            · exact ok_root_4_3_4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2121)
            · exact ok_root_4_3_4_b2
            · exact ok_root_4_3_4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2130)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2130)
            · exact ok_root_4_3_4_b4
            · exact ok_root_4_3_4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2130)
            · exact ok_root_4_3_4_b6
            · exact ok_root_4_3_4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2380)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2181)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2135)
            · exact ok_root_4_3_4_b8
            · exact ok_root_4_3_4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2188)
            · exact ok_root_4_3_4_b10
            · exact ok_root_4_3_4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2380)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2380)
            · exact ok_root_4_3_4_b12
            · exact ok_root_4_3_4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2380)
            · exact ok_root_4_3_4_b14
            · exact ok_root_4_3_4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2384)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2384)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2382)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2381)
            · exact ok_root_4_3_4_b16
            · exact ok_root_4_3_4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2383)
            · exact ok_root_4_3_4_b18
            · exact ok_root_4_3_4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2384)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2384)
            · exact ok_root_4_3_4_b20
            · exact ok_root_4_3_4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2384)
            · exact ok_root_4_3_4_b22
            · exact ok_root_4_3_4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2597)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2423)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2386)
            · exact ok_root_4_3_4_b24
            · exact ok_root_4_3_4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2430)
            · exact ok_root_4_3_4_b26
            · exact ok_root_4_3_4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2597)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2597)
            · exact ok_root_4_3_4_b28
            · exact ok_root_4_3_4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2597)
            · exact ok_root_4_3_4_b30
            · exact ok_root_4_3_4_b31

theorem ok_root_4_3_5 : run_root_4_3 T5_5 suffix2598 = some suffix2730 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_5 ([0, 2984793761384218630, 0, 13, 4249454118922555494, 3582499161929335842, 0, 3593868206891393254, 2247021296704626694, 2309289183217197062, 2814270388489438314, 1472375721766293974, 2642031054613922686, 1885779234678116862, 1, 1, 1, 1, 0, 3673028551464297438, 2228443535816859654, 1, 1, 1, 3299097841156130530, 13, 1805368539135517110, 1607201290359054342, 3483033432682407394, 2425480418457527118, 2227559357566779742, 1, 1, 1, 1, 1, 1, 3190423125488881670, 1, 1463, 1, 3315882286299799678, 1, 2235916710570098694, 1, 2254791992031338502, 0, 17, 1, 17, 441351435839553638, 17, 1372395720703693110, 1, 431764463646666758, 1, 1, 17, 1, 1, 1160647831546380294, 1, 1, 17, 1, 1, 1, 1, 1, 2407220304685228038, 1, 1858195193381691398, 1, 2498501123521003526, 2263606837265326086, 1, 0, 1, 3207936605809258502, 2847381307870973958, 0, 1, 1, 0, 1, 1, 1, 1, 1, 2667848496680767494, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2730
  | decide +kernel

theorem ok_root_4_3_6 : run_root_4_3 T5_6 suffix2730 = some suffix2731 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_6 ([2925660132990844934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2731
  | decide +kernel

theorem ok_root_4_3_7 : run_root_4_3 T5_7 suffix2731 = some suffix2731 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2731
  | decide +kernel

theorem ok_root_4_3_8 : run_root_4_3 T5_8 suffix2731 = some suffix2731 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2731
  | decide +kernel

theorem ok_root_4_3_9 : run_root_4_3 T5_9 suffix2731 = some suffix2731 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2731
  | decide +kernel

theorem ok_root_4_3_10 : run_root_4_3 T5_10 suffix2731 = some suffix2731 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2731
  | decide +kernel

theorem ok_root_4_3_11 : run_root_4_3 T5_11 suffix2731 = some suffix2731 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2731
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix2114 = some suffix2731 := by
  have h12 : allH [] run_root_4_3 suffix2731 = some suffix2731 := rfl
  have h11 := prepend (f := run_root_4_3) ok_root_4_3_11 h12
  have h10 := prepend (f := run_root_4_3) ok_root_4_3_10 h11
  have h9 := prepend (f := run_root_4_3) ok_root_4_3_9 h10
  have h8 := prepend (f := run_root_4_3) ok_root_4_3_8 h9
  have h7 := prepend (f := run_root_4_3) ok_root_4_3_7 h8
  have h6 := prepend (f := run_root_4_3) ok_root_4_3_6 h7
  have h5 := prepend (f := run_root_4_3) ok_root_4_3_5 h6
  have h4 := prepend (f := run_root_4_3) ok_root_4_3_4 h5
  have h3 := prepend (f := run_root_4_3) ok_root_4_3_3 h4
  have h2 := prepend (f := run_root_4_3) ok_root_4_3_2 h3
  have h1 := prepend (f := run_root_4_3) ok_root_4_3_1 h2
  have h0 := prepend (f := run_root_4_3) ok_root_4_3_0 h1
  exact h0

theorem ok_root_4_4 : run_root_4 T4_4 suffix2731 = some suffix2781 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([0, 0, 3466482138222695602, 2867744855987142662, 2678325288065318918, 2569966552484943754, 0, 17, 5, 1053216707486684150, 5, 1813912572341506054, 1777746748544278534, 1, 989745113817158174, 899734298768109574, 5, 1453162206849847302, 2219028736136318982, 1, 2443198398082945950, 0, 13, 1, 13, 1335822410957455366, 13, 1, 13, 13, 2173165889419894790, 0, 1, 1, 0, 1318541847333286238, 1, 1061700616224129030, 1462142665403908102, 1, 1867703589155880966, 1957608602241245190, 1, 0, 1, 1, 1, 1, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2781
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix2781 = some suffix2782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([1684345338558112438] ++ tail) = some tail from by
      intro tail
      rfl) suffix2782
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix2782 = some suffix2782 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2782
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix2782 = some suffix2783 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2783
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix2783 = some suffix2791 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([0, 0, 0, 0, 2777997218943344646, 3061808662361935878, 0, 4188143107734246026] ++ tail) = some tail from by
      intro tail
      rfl) suffix2791
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix2791 = some suffix2793 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2793
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix2793 = some suffix2793 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2793
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix2793 = some suffix2793 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2793
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix2112 = some suffix2793 := by
  have h12 : allH [] run_root_4 suffix2793 = some suffix2793 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix2793 = some suffix2958 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 0, 3520446316008263686, 0, 2552198032541933574, 2291041713245839366, 2822475239254728710, 0, 0, 0, 3672222579492343814, 3190372096928651074, 3544586485901481114, 3144478318938560754, 3000948019198695610, 368463945484365742, 0, 1652025023742538914, 1957979527316072714, 1381391231932995514, 1741582445090163202, 0, 4033203740977885854, 3563940733819396798, 13, 3370338752169465530, 0, 2777481432831971334, 1, 2021971104087404726, 2579618512509747206, 2137654523684392966, 1805226576136729430, 2300253975954337798, 0, 1, 3038243538704474118, 1, 1, 2938935164292939782, 3433197715487506438, 0, 3119969804805604094, 17, 3211062633483600470, 5, 2075275427951838962, 2723987289491825818, 13, 2993992160707197562, 2039054548614051154, 0, 3862242602121064670, 3547308523547267966, 5, 5, 0, 2894399956605231110, 2759186105707274246, 3334513673930596358, 3254687115523396366, 2930358986652585990, 3442433888121524758, 3245461185880921546, 5, 2632795706696589734, 3342985217857073726, 3119157785997088322, 3271199696214824762, 2191769008541045094, 1, 5, 5, 9, 9, 2335663967873193290, 5, 3388293355505980826, 3073805550425741626, 5, 2605563741122598306, 5, 5, 0, 9, 9, 1624686767006717314, 1831540089851056470, 9, 0, 9, 9, 0, 9, 9, 9, 9, 9, 9, 9, 9, 3225191930129433142, 9, 9, 9, 0, 9, 13, 2263806489122138010, 13, 2570033671453506466, 13, 9, 13, 9, 9, 0, 3316673573893153850, 0, 9, 9, 9, 9, 2398309252752376670, 3054530249275847638, 2830610535865964426, 3171830164866734066, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3243487562936882994, 2893230393975118434, 3018830587738724770, 9, 2981786005931292938, 2712628866416909234, 2919280745157499562, 9, 9, 9, 5, 9, 9, 9, 2767570147592902490, 9, 2686030056391711010, 0, 2955648174544394618, 2883898443636414746, 881707349278347262, 0, 0, 3210042123344681882, 3046784124305021242, 2678014509201120422, 2893063440023165522, 2704035701564905898] ++ tail) = some tail from by
      intro tail
      rfl) suffix2958
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix2958 = some suffix2988 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2291230811462402054, 2552685493706219526, 2516674469161205766, 1310544900086301942, 17, 7778144486959978, 0, 0, 3071716857263610354, 9, 3035433195624957618, 1778919585501535502, 1080860845247024574, 684525159731523006, 0, 0, 1650085538443266290, 2702535358424918162, 2190728866246650722, 2775129617215232658, 9, 0, 2928331804878313954, 2471998064550747366, 1697659154321931782, 1903861565189319402, 0, 13, 2784312781279763202, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2988
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix2988 = some suffix3003 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 17, 2684151754792798506, 0, 0, 783430220781723254, 3144432032270363498, 2612094298709117250, 17, 0, 2651649623826897546, 2571190356876262202, 2327094377527593578, 2460241371195869850, 2445353733408693114] ++ tail) = some tail from by
      intro tail
      rfl) suffix3003
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3003 = some suffix3127 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 0, 3851932460113642882, 9, 0, 4131762919616135774, 4005274998877832070, 4276142316782772230, 3618862211178005890, 4213680547384664422, 3501575106711062050, 4042358905967870686, 4184869623296450766, 3663449606758573114, 4042253833745850374, 3878990363235186154, 4158855955570070318, 3770371808550921826, 4068370452161672190, 3582420582228752234, 3862057570634331426, 3564045432236599210, 0, 3987894417280865402, 3493174838301456138, 4025066122276615290, 3654899803953997906, 4439053904713905714, 3672449397470544382, 3826056076295544838, 4374183724344549990, 4474064017162641414, 3164227871544902866, 3637554828299555214, 3663660713132975562, 4565014094877299070, 5, 3091854420921555314, 5, 3537323382242548418, 3555734167033485634, 3397273213636621842, 3923319038524405498, 4212284274671359138, 9, 3155116488923289146, 3415365737601341714, 3663618368771987218, 3841576559456535778, 4275070202868523214, 3672933216946033134, 3473437152893331114, 0, 3824556102270705670, 3600278217805611014, 9, 3083331273139822598, 3271549071229379318, 3591841845994266630, 9, 2920595073477877766, 3535754744651015314, 4049781249589113078, 9, 2973740759092610762, 3451650488901637070, 9, 0, 4177802004855848966, 4177758733520081430, 0, 4412209512745811974, 5, 3790159443514103098, 0, 3493036028109627398, 3979205496384180230, 3091750276203806726, 0, 0, 3897971038530634834, 3608913829819950434, 4302978345989693582, 3653426759683663914, 0, 3942268162747271026, 4609311389882606754, 4355381654601644850, 4608511938069158074, 3598381221851572082, 0, 4175973649631223814, 4022616075197662158, 4455758441195626502, 4608067369107256174, 3414226355795701926, 3370330324464525318, 4130299395188879366, 3652521780009543674, 4535693946580251722, 4373001545942402882, 2999403712505857410, 3652760391213236446, 3625404471907681466, 3526324781336139562, 0, 3817136287348293638, 0, 4609330678344021586, 0, 4024099989262442502, 1, 3798172751851868166, 4608900125619392870, 4438511436449050630, 4608139253696496818, 3581974158036041734, 3483528413197451270, 4436387248730726406, 4014337631048785926, 3853359740295495686, 4607444464489329422, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3127
  | decide +kernel

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_6.v).add T2_0.v).add T3_9.v).add v.v) T1_6 T2_0 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix3127 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([3147345250700236754] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix3128 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix3128 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix3128 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix3128 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix3128 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix3128 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix3128 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix3128 = some suffix3236 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([0, 0, 3272384106597246578, 2974935424883115818, 3335496074140959850, 3047080980437276922, 3344608981783377810, 3073873879665813722, 0, 13, 3173995408389797794, 13, 2588215195714570106, 3021048943381230842, 13, 3245793517432620674, 13, 2777164533888719578, 5, 3137240933838486558, 3272551919490439890, 13, 9, 2723289147002329106, 2848808419673422562, 3182453513439418706, 1975927956749048562, 2201402813458840074, 13, 2534400698419280602, 2642064876710078834, 2803437999857780890, 0, 9, 2570540065547141702, 2560762589317539434, 3047687910965789398, 13, 2309194328479614722, 9, 2461948105141641222, 1714890701967819826, 9, 2362138734697203938, 0, 9, 9, 2191503652576847554, 2597153439553983438, 9, 1471882105470461274, 1570757964931090602, 1859314028452652650, 9, 9, 2038522908973261142, 9, 9, 1453691733561574334, 9, 9, 9, 2470191706151065658, 9, 9, 9, 1903432151433484730, 9, 9, 9, 9, 1669873011119585338, 1795414535655729802, 2003024390090750282, 9, 2146160390048310254, 1327243232032712426, 2146809655296985418, 0, 3808682439335854086, 0, 4043629940922290934, 2957998547520628538, 5, 5, 3371834095708411754, 3565674146954220978, 2904087585926158778, 3165314763395700714, 2858615890806569266, 0, 3426250622882267142, 2688020064788882474, 1, 2129688455727841286, 2714630175307420398, 3335981393212617486, 3728125135199146054, 2417910036086175458, 2967701819871990710, 2624061443906174982, 2894365785316524038, 1670005429256913814, 2246801137083744262, 3628759975218765830, 0, 1724320113467902378, 729306251679860594] ++ tail) = some tail from by
      intro tail
      rfl) suffix3236
  | decide +kernel

noncomputable def run_root_9_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_9.v).add T4_9.v).add v.v) T1_6 T2_0 T3_9 T4_9 v

theorem ok_root_9_9_0 : run_root_9_9 T5_0 suffix3236 = some suffix3236 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3236
  | decide +kernel

theorem ok_root_9_9_1 : run_root_9_9 T5_1 suffix3236 = some suffix3236 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3236
  | decide +kernel

theorem ok_root_9_9_2 : run_root_9_9 T5_2 suffix3236 = some suffix3460 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_2 ([0, 13, 3326233787903624554, 3388897154070103658, 3073618792775624954, 0, 13, 3475072477449545690, 3244570860653108202, 3925089393290984298, 4428683309711854910, 13, 2849274439677299586, 13, 2974029427721251034, 0, 2884537976827127690, 3389354551380706530, 13, 3780534399371597482, 13, 2532905362717398250, 3091862044550737926, 3009539254657955458, 3626884375863358118, 13, 2209754496713483690, 2632600279860868834, 2919784025551268450, 0, 3325723615236786602, 4609733423111042298, 4320095541428800734, 4608775351011338642, 2281759314141735530, 3925238926613567262, 13, 4420005964260554990, 2379968758851478762, 4199013732285215330, 3950250617559730058, 4608388461549355710, 1651360920223500162, 3362157054220063854, 2461357941197375898, 1483, 2874653148515933286, 3163174173342177866, 3895954065275846654, 4265627955901767062, 2218032299537079966, 4203666057975904758, 3001042864085573630, 3636164880735821822, 9, 3685032466236581206, 3350684680646573174, 4607509187928528698, 9, 1483, 2487148379231567846, 1483, 3490751513887083482, 0, 13, 4607231258721852178, 4607997390248298442, 13, 3798478428298033658, 4608431485810596990, 21, 4032006906839150590, 17, 4345980514316037050, 3351378089012113406, 4607525761465490306, 4562442209162432510, 2218286707170339570, 0, 13, 13, 13, 1561873867274987378, 13, 13, 13, 1651369716013071918, 1876857560670518718, 13, 2659868168193769246, 13, 13, 13, 1079404059771923442, 1273322906927929986, 1767953132653342158, 1483, 13, 980962292295740178, 13, 13, 0, 13, 13, 13, 2929459622762548942, 3626937167821148158, 13, 2279908605109282770, 0, 9, 2182092919352467462, 2649072163871740478, 4220559886698033662, 9, 1444354680819392910, 1758778808052405746, 3374643198460343318, 9, 9, 2307666140420116486, 9, 9, 1578838382941294598, 9, 9, 9, 3706714955796129038, 9, 9, 1730808542532274674, 1483, 9, 9, 9, 9, 9, 9, 2873301724233259322, 0, 3706467998026610138, 4607294004403351814, 4607276557012776522, 2685772662213974146, 4085578508304082562, 4031843551737280642, 2774478628287672782, 3063413189522386950, 3805768195114005134, 1974142864526931130, 2388773603832230358, 3108769108372485378, 17, 3679448130998011826, 17, 2765215307371957710, 1483, 4048741924946349190, 3044440936410350558, 1837694430101596314, 2949885321026393786, 3251605264221141050, 1551490080032770562, 0, 9, 819061404491088946, 13, 1624585612242736714, 13, 13, 9, 9, 773620787805180486, 9, 818771132666926578, 9, 944358481121036138, 1006827341627665290, 1483, 9, 440539459882928354, 13, 998646837082720874, 9, 9, 844830705755465234, 9, 9, 224111453633349618, 2136271935714970306, 0, 13, 2326601795468802074, 13, 13, 13, 1687161017798202562, 2470163044123014914, 13, 13, 1884360627458469214, 1483, 3270835992435461750, 13, 1723207406749936554, 13, 933925228171471554, 2175881160011241686, 2018487851694832862, 2495816635269307170, 13, 989199832959609234, 1794772419302603538, 0, 3653383283607074306, 13, 3562353242995603586, 3144361369352764186, 0, 13, 13, 1318252876902124034, 1831197040917949066, 2519363775273954854] ++ tail) = some tail from by
      intro tail
      rfl) suffix3460
  | decide +kernel

theorem ok_root_9_9_3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_6.l T2_0.l T3_9.l T4_9.l T5_3.l suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_6.l T2_0.l T3_9.l T4_9.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_9_9_3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_6.l T2_0.l T3_9.l T4_9.l T5_3.r suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_6.l T2_0.l T3_9.l T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_9_9_3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_6.l T2_0.l T3_9.l T4_9.r T5_3.l suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_6.l T2_0.l T3_9.l T4_9.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_9_9_3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_6.l T2_0.l T3_9.l T4_9.r T5_3.r suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_6.l T2_0.l T3_9.l T4_9.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_9_9_3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_6.l T2_0.l T3_9.r T4_9.l T5_3.l suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_6.l T2_0.l T3_9.r T4_9.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_9_9_3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_6.l T2_0.l T3_9.r T4_9.l T5_3.r suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_6.l T2_0.l T3_9.r T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_9_9_3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_6.l T2_0.l T3_9.r T4_9.r T5_3.l suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_6.l T2_0.l T3_9.r T4_9.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_9_9_3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_6.l T2_0.l T3_9.r T4_9.r T5_3.r suffix3461 = some suffix3461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_6.l T2_0.l T3_9.r T4_9.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3461
  | decide +kernel

theorem ok_root_9_9_3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_6.l T2_0.r T3_9.l T4_9.l T5_3.l suffix3461 = some suffix3462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_6.l T2_0.r T3_9.l T4_9.l T5_3.l ([4069820307545325710] ++ tail) = some tail from by
      intro tail
      rfl) suffix3462
  | decide +kernel

theorem ok_root_9_9_3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_6.l T2_0.r T3_9.l T4_9.l T5_3.r suffix3462 = some suffix3462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_6.l T2_0.r T3_9.l T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3462
  | decide +kernel

theorem ok_root_9_9_3_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_6.l T2_0.r T3_9.l T4_9.r T5_3.l suffix3462 = some suffix3463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_6.l T2_0.r T3_9.l T4_9.r T5_3.l ([4294498910190850694] ++ tail) = some tail from by
      intro tail
      rfl) suffix3463
  | decide +kernel

theorem ok_root_9_9_3_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_6.l T2_0.r T3_9.l T4_9.r T5_3.r suffix3463 = some suffix3463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_6.l T2_0.r T3_9.l T4_9.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3463
  | decide +kernel

theorem ok_root_9_9_3_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_6.l T2_0.r T3_9.r T4_9.l T5_3.l suffix3463 = some suffix3463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_6.l T2_0.r T3_9.r T4_9.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3463
  | decide +kernel

theorem ok_root_9_9_3_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_6.l T2_0.r T3_9.r T4_9.l T5_3.r suffix3463 = some suffix3463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_6.l T2_0.r T3_9.r T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3463
  | decide +kernel

theorem ok_root_9_9_3_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_6.l T2_0.r T3_9.r T4_9.r T5_3.l suffix3463 = some suffix3463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_6.l T2_0.r T3_9.r T4_9.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3463
  | decide +kernel

theorem ok_root_9_9_3_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_6.l T2_0.r T3_9.r T4_9.r T5_3.r suffix3463 = some suffix3463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_6.l T2_0.r T3_9.r T4_9.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3463
  | decide +kernel

theorem ok_root_9_9_3_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_6.r T2_0.l T3_9.l T4_9.l T5_3.l suffix3463 = some suffix3473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_6.r T2_0.l T3_9.l T4_9.l T5_3.l ([0, 4286305350201222498, 13, 4177793250926532890, 4322261085202683626, 4609479115359099706, 3345193765953829698, 3872590460522338770, 3754559535995653318, 4610925487626894486] ++ tail) = some tail from by
      intro tail
      rfl) suffix3473
  | decide +kernel

theorem ok_root_9_9_3_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_6.r T2_0.l T3_9.l T4_9.l T5_3.r suffix3473 = some suffix3474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_6.r T2_0.l T3_9.l T4_9.l T5_3.r ([4611164241414968698] ++ tail) = some tail from by
      intro tail
      rfl) suffix3474
  | decide +kernel

theorem ok_root_9_9_3_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_6.r T2_0.l T3_9.l T4_9.r T5_3.l suffix3474 = some suffix3474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_6.r T2_0.l T3_9.l T4_9.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3474
  | decide +kernel


end MUB6Joint.Seed0Native.Slab06_00
