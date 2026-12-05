import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_05.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_0_4 : run_root_1_0 T5_4 suffix2577 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_4 ([0, 1391609066182834898, 216170096359696650, 963766608772545354, 1125427811301988406, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_1_0_5 : run_root_1_0 T5_5 suffix2583 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_1_0_6 : run_root_1_0 T5_6 suffix2583 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_1_0_7 : run_root_1_0 T5_7 suffix2583 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_1_0_8 : run_root_1_0 T5_8 suffix2583 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_1_0_9 : run_root_1_0 T5_9 suffix2583 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_1_0_10 : run_root_1_0 T5_10 suffix2583 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_1_0_11 : run_root_1_0 T5_11 suffix2583 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_1_0 : run_root_1 T4_0 suffix58 = some suffix2583 := by
  have h12 : allH [] run_root_1_0 suffix2583 = some suffix2583 := rfl
  have h11 := prepend (f := run_root_1_0) ok_root_1_0_11 h12
  have h10 := prepend (f := run_root_1_0) ok_root_1_0_10 h11
  have h9 := prepend (f := run_root_1_0) ok_root_1_0_9 h10
  have h8 := prepend (f := run_root_1_0) ok_root_1_0_8 h9
  have h7 := prepend (f := run_root_1_0) ok_root_1_0_7 h8
  have h6 := prepend (f := run_root_1_0) ok_root_1_0_6 h7
  have h5 := prepend (f := run_root_1_0) ok_root_1_0_5 h6
  have h4 := prepend (f := run_root_1_0) ok_root_1_0_4 h5
  have h3 := prepend (f := run_root_1_0) ok_root_1_0_3 h4
  have h2 := prepend (f := run_root_1_0) ok_root_1_0_2 h3
  have h1 := prepend (f := run_root_1_0) ok_root_1_0_1 h2
  have h0 := prepend (f := run_root_1_0) ok_root_1_0_0 h1
  exact h0

theorem ok_root_1_1 : run_root_1 T4_1 suffix2583 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([0, 0, 2037399572578414590, 3626423483283546014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix2587 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix2587 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix2587 = some suffix2589 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2589
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix2589 = some suffix2642 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([0, 1398623337929460074, 1070081064456493858, 7266620731696930, 7267260203034898, 0, 9, 1632546927818693846, 0, 1262469348479084338, 6185736100918706, 9, 1398324459746694226, 0, 21, 168622292939918010, 7337628179123638, 21, 21, 1361285456353732538, 384462008928553930, 6001739609200122, 21, 2407613813698922802, 2048104297069927678, 286647500313548506, 8001110407621338, 9, 2659648946036775546, 1362076572150424690, 169335214561126298, 2370566881879792354, 0, 1658290716978227258, 5712237472187930, 9, 1505928787967837386, 2876260853786204818, 2218691327651366442, 0, 2714500712109237890, 0, 0, 1795029452426583262, 0, 7092359959887734, 21, 7839426295606242, 5, 277946334655420474, 1490036820308663234, 1350725548988438050, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2642
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix2642 = some suffix2658 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([0, 7135301486319082, 0, 21, 21, 6660939931300534, 21, 187364503721964110, 1007711409107702126, 0, 1138458627436573094, 0, 0, 8122392049280274, 296400207104558054, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2658
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix2658 = some suffix2659 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([125122381818466310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2659
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix2659 = some suffix2660 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([2290892358611628038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2660
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix2660 = some suffix2662 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([2903443564929216558, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2662
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix2662 = some suffix2666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([2767631270048241306, 9, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2666
  | decide +kernel

noncomputable def run_root_1_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_1.v).add T4_11.v).add v.v) T1_4 T2_5 T3_1 T4_11 v

theorem ok_root_1_11_0 : run_root_1_11 T5_0 suffix2666 = some suffix2666 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2666
  | decide +kernel

theorem ok_root_1_11_1 : run_root_1_11 T5_1 suffix2666 = some suffix2668 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_1 ([0, 1398588690489409070] ++ tail) = some tail from by
      intro tail
      rfl) suffix2668
  | decide +kernel

theorem ok_root_1_11_2 : run_root_1_11 T5_2 suffix2668 = some suffix2777 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_2 ([0, 9, 8573089797078454, 962755011471531702, 8493268190592782, 1552727846850907454, 1034589443303472158, 8151332925717574, 1722056928202067570, 0, 53071954487278466, 21, 70729776599399566, 7679639706999762, 233427234176629698, 8247373415209778, 178913052991683926, 7820462675270798, 7886690995649290, 21, 7477372408282142, 7495222476684114, 188180402395937570, 8036546489735818, 133587129396624574, 7556915034635226, 332576545883290386, 53371038737627826, 323252318302632982, 44090808755813306, 9, 233893487001467594, 512658760372583630, 125481194228808806, 278392896414022250, 8203384620309002, 260021912942410634, 7882018339658514, 539865836014271066, 206661088115161562, 467332862580882426, 7431294332853878, 1336410332929690418, 1858115139881974918, 0, 539425691699806046, 8291335907434286, 8582246751501074, 322826638528085750, 537884752525299710, 2209555271281937582, 9, 9, 1134349997306920030, 1080386490601969986, 1381511638476446674, 0, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 2723282219431520746, 1071378041511763406, 9, 1143041035429370498, 0, 827770022846790426, 9, 0, 395952447522077178, 647872062169283442, 368692951875844866, 801637452341959090, 972527350560275410, 585393713316887402, 639015134911527282, 359792018446088458, 593662084567268002, 314482974278023722, 9, 675492948657305738, 900250223731800762, 1174465640391506514, 756363142040123914, 1373559235945281946, 981367502044920170, 729192388769085674, 9, 1247467495875196994, 0, 1913411512377788954, 9, 1832276608039127330, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2777
  | decide +kernel

theorem ok_root_1_11_3 : run_root_1_11 T5_3 suffix2777 = some suffix2969 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_3 ([0, 8230412714318794, 157597022924414974, 8362371993398162, 549437032940285694, 612488047493438710, 7922858897611426, 0, 21, 21, 7794375328840610, 21, 21, 21, 21, 7983122003852042, 21, 8652075126618674, 8317519039044482, 8229854788418226, 21, 7811907519781474, 21, 8432473612343626, 0, 791, 739, 791, 739, 739, 739, 791, 739, 739, 739, 21, 739, 739, 791, 791, 739, 739, 791, 739, 739, 791, 791, 739, 739, 7975077479438794, 0, 21, 21, 8635976715832242, 0, 8239011033292134, 7049580115267286, 21, 2092893707434343638, 702558947717200346, 504400297833028750, 369292747727137626, 2750756970604493418, 432343219191756994, 0, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 791, 8175587504991078, 2831633090278799682, 2966869284325693442, 8654214742817698, 0, 134734246458686306, 8589708590176978, 558442476042066810, 369291523972840146, 8995295134641166, 1805431086753041494, 1472675412504525786, 0, 107722148969183642, 80497863418706594, 8361345304844810, 495392755392772386, 234183431762664130, 8994886623418882, 80568919139547306, 35303881168648634, 8176979639327026, 315240231953496050, 0, 467851935664306138, 377744784606885834, 739, 739, 791, 531254409993123578, 739, 739, 791, 21, 739, 739, 791, 791, 739, 739, 666265474417293058, 576149518693693178, 739, 739, 1026817674782258714, 900716885333358082, 739, 739, 648215990345135794, 558100034629924522, 739, 739, 981781764433106354, 846673775729472922, 739, 739, 8687431611873450, 477166439602583954, 17, 1116889327808854266, 900716696387893322, 449995686323157098, 170807805727471586, 972774418956400514, 729580194091374274, 0, 8916061436410138, 8582170897004506, 576458030438626778, 0, 1643556277628586442, 1418631640898685194, 3002949616205621426, 3255424445451884522, 1526454312131139354, 0, 791, 791, 791, 791, 791, 791, 791, 791, 791, 739, 791, 791, 1643811287218820554, 1553739329156961682, 9, 2607327482648741042, 791, 791, 791, 791, 791, 1175437604668688210, 3110948368454829946, 3390471299708491298, 2255878924521662498, 2139154959095318346, 2228875176641660602, 2058143260205352290, 9, 3466996922455221538, 0, 1454660876456691698, 1143912820113516042, 2013107573621900338] ++ tail) = some tail from by
      intro tail
      rfl) suffix2969
  | decide +kernel

theorem ok_root_1_11_4 : run_root_1_11 T5_4 suffix2969 = some suffix2970 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2970
  | decide +kernel

theorem ok_root_1_11_5 : run_root_1_11 T5_5 suffix2970 = some suffix2971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_5 ([2201119365519120570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2971
  | decide +kernel

theorem ok_root_1_11_6 : run_root_1_11 T5_6 suffix2971 = some suffix2971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2971
  | decide +kernel

theorem ok_root_1_11_7 : run_root_1_11 T5_7 suffix2971 = some suffix2971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2971
  | decide +kernel

theorem ok_root_1_11_8 : run_root_1_11 T5_8 suffix2971 = some suffix2971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2971
  | decide +kernel

theorem ok_root_1_11_9 : run_root_1_11 T5_9 suffix2971 = some suffix2971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2971
  | decide +kernel

theorem ok_root_1_11_10 : run_root_1_11 T5_10 suffix2971 = some suffix2971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2971
  | decide +kernel

theorem ok_root_1_11_11 : run_root_1_11 T5_11 suffix2971 = some suffix2971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2971
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix2666 = some suffix2971 := by
  have h12 : allH [] run_root_1_11 suffix2971 = some suffix2971 := rfl
  have h11 := prepend (f := run_root_1_11) ok_root_1_11_11 h12
  have h10 := prepend (f := run_root_1_11) ok_root_1_11_10 h11
  have h9 := prepend (f := run_root_1_11) ok_root_1_11_9 h10
  have h8 := prepend (f := run_root_1_11) ok_root_1_11_8 h9
  have h7 := prepend (f := run_root_1_11) ok_root_1_11_7 h8
  have h6 := prepend (f := run_root_1_11) ok_root_1_11_6 h7
  have h5 := prepend (f := run_root_1_11) ok_root_1_11_5 h6
  have h4 := prepend (f := run_root_1_11) ok_root_1_11_4 h5
  have h3 := prepend (f := run_root_1_11) ok_root_1_11_3 h4
  have h2 := prepend (f := run_root_1_11) ok_root_1_11_2 h3
  have h1 := prepend (f := run_root_1_11) ok_root_1_11_1 h2
  have h0 := prepend (f := run_root_1_11) ok_root_1_11_0 h1
  exact h0

theorem ok_root_1 : run_root T3_1 suffix58 = some suffix2971 := by
  have h12 : allH [] run_root_1 suffix2971 = some suffix2971 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add v.v) T1_4 T2_5 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix2971 = some suffix3001 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([0, 3699068952220016110, 3501763162297670562, 0, 0, 3789386910309292258, 2983787553087297810, 0, 4014945320680036402, 3816751624336971690, 3816258897358887154, 3699253199484491882, 9, 4078312460635870922, 4014830859981953098, 3861690786353518546, 0, 5, 5, 3898062785459787402, 5, 5, 0, 5, 3807251637999769882, 3717258750352955554, 3289891392825858242, 0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3001
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix3001 = some suffix3002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3002
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix3002 = some suffix3002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3002
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix3002 = some suffix3002 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3002
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix3002 = some suffix3004 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3004
  | decide +kernel

noncomputable def run_root_2_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_5.v).add T3_2.v).add T4_5.v).add v.v) T1_4 T2_5 T3_2 T4_5 v

theorem ok_root_2_5_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.l T4_5.l T5_0.l suffix3005 = some suffix3006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.l T4_5.l T5_0.l ([2351921394048060402] ++ tail) = some tail from by
      intro tail
      rfl) suffix3006
  | decide +kernel

theorem ok_root_2_5_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.l T4_5.l T5_0.r suffix3006 = some suffix3007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.l T4_5.l T5_0.r ([2100111438622281358] ++ tail) = some tail from by
      intro tail
      rfl) suffix3007
  | decide +kernel

theorem ok_root_2_5_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.l T4_5.r T5_0.l suffix3007 = some suffix3024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.l T4_5.r T5_0.l ([0, 1703430522613114826, 95699039654991314, 2081310528523364434, 626657465315522146, 2189292281291703866, 1040927788526449706, 2459103544165713610, 1432292269464179914, 2947218936533419818, 1812330006814123242, 3118083043355682738, 2172265978664060282, 9, 9, 3270550955189364282, 2504948368680911882] ++ tail) = some tail from by
      intro tail
      rfl) suffix3024
  | decide +kernel

theorem ok_root_2_5_0_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.l.l T4_5.r.l T5_0.r.l suffix3025 = some suffix3026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.l.l T4_5.r.l T5_0.r.l ([798633320260086706] ++ tail) = some tail from by
      intro tail
      rfl) suffix3026
  | decide +kernel

theorem ok_root_2_5_0_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.l.l T4_5.r.l T5_0.r.r suffix3026 = some suffix3027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.l.l T4_5.r.l T5_0.r.r ([241330822267400190] ++ tail) = some tail from by
      intro tail
      rfl) suffix3027
  | decide +kernel

theorem ok_root_2_5_0_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.l.l T4_5.r.r T5_0.r.l suffix3027 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.l.l T4_5.r.r T5_0.r.l ([6836045503552066] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_2_5_0_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.l.l T4_5.r.r T5_0.r.r suffix3028 = some suffix3029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.l.l T4_5.r.r T5_0.r.r ([7460859359960174] ++ tail) = some tail from by
      intro tail
      rfl) suffix3029
  | decide +kernel

theorem ok_root_2_5_0_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.l.r T4_5.r.l T5_0.r.l suffix3029 = some suffix3030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.l.r T4_5.r.l T5_0.r.l ([1406051586947828846] ++ tail) = some tail from by
      intro tail
      rfl) suffix3030
  | decide +kernel

theorem ok_root_2_5_0_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.l.r T4_5.r.l T5_0.r.r suffix3030 = some suffix3052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.l.r T4_5.r.l T5_0.r.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix3052
  | decide +kernel

theorem ok_root_2_5_0_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.l.r T4_5.r.r T5_0.r.l suffix3052 = some suffix3053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.l.r T4_5.r.r T5_0.r.l ([5938285561400422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3053
  | decide +kernel

theorem ok_root_2_5_0_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.l.r T4_5.r.r T5_0.r.r suffix3053 = some suffix3085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.l.r T4_5.r.r T5_0.r.r ([0, 555, 555, 555, 555, 351, 555, 555, 555, 351, 555, 555, 351, 351, 555, 555, 555, 351, 555, 555, 351, 351, 555, 555, 351, 351, 555, 555, 351, 351, 555, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix3085
  | decide +kernel

theorem ok_root_2_5_0_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.l.l T4_5.r.l T5_0.r.l suffix3085 = some suffix3086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.l.l T4_5.r.l T5_0.r.l ([1145362967753857530] ++ tail) = some tail from by
      intro tail
      rfl) suffix3086
  | decide +kernel

theorem ok_root_2_5_0_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.l.l T4_5.r.l T5_0.r.r suffix3086 = some suffix3087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.l.l T4_5.r.l T5_0.r.r ([447700922711084478] ++ tail) = some tail from by
      intro tail
      rfl) suffix3087
  | decide +kernel

theorem ok_root_2_5_0_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.l.l T4_5.r.r T5_0.r.l suffix3087 = some suffix3088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.l.l T4_5.r.r T5_0.r.l ([420538939647195090] ++ tail) = some tail from by
      intro tail
      rfl) suffix3088
  | decide +kernel

theorem ok_root_2_5_0_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.l.l T4_5.r.r T5_0.r.r suffix3088 = some suffix3089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.l.l T4_5.r.r T5_0.r.r ([6823766195358302] ++ tail) = some tail from by
      intro tail
      rfl) suffix3089
  | decide +kernel

theorem ok_root_2_5_0_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.l.r T4_5.r.l T5_0.r.l suffix3089 = some suffix3090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.l.r T4_5.r.l T5_0.r.l ([1441755714503707562] ++ tail) = some tail from by
      intro tail
      rfl) suffix3090
  | decide +kernel

theorem ok_root_2_5_0_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.l.r T4_5.r.l T5_0.r.r suffix3090 = some suffix3091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.l.r T4_5.r.l T5_0.r.r ([973715711775387646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3091
  | decide +kernel

theorem ok_root_2_5_0_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.l.r T4_5.r.r T5_0.r.l suffix3091 = some suffix3092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.l.r T4_5.r.r T5_0.r.l ([559226599026641186] ++ tail) = some tail from by
      intro tail
      rfl) suffix3092
  | decide +kernel

theorem ok_root_2_5_0_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.l.r T4_5.r.r T5_0.r.r suffix3092 = some suffix3125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.l.r T4_5.r.r T5_0.r.r ([0, 5838174192692570, 351, 555, 21, 351, 351, 555, 351, 319764016986977386, 5794769298750838, 21, 21, 788138086100038874, 351, 5039919604602042, 5897262982313746, 351, 351, 555, 351, 351, 351, 351, 351, 573335686851918554, 351, 4846285882102638, 6498375123688154, 351, 351, 555, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix3125
  | decide +kernel

theorem ok_root_2_5_0_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.l.l T4_5.r.l T5_0.r.l suffix3125 = some suffix3126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.l.l T4_5.r.l T5_0.r.l ([2731600307776227770] ++ tail) = some tail from by
      intro tail
      rfl) suffix3126
  | decide +kernel

theorem ok_root_2_5_0_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.l.l T4_5.r.l T5_0.r.r suffix3126 = some suffix3127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.l.l T4_5.r.l T5_0.r.r ([557632757913018366] ++ tail) = some tail from by
      intro tail
      rfl) suffix3127
  | decide +kernel

theorem ok_root_2_5_0_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.l.l T4_5.r.r T5_0.r.l suffix3127 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.l.l T4_5.r.r T5_0.r.l ([853784016056207298] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_2_5_0_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.l.l T4_5.r.r T5_0.r.r suffix3128 = some suffix3148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.l.l T4_5.r.r T5_0.r.r ([0, 555, 555, 555, 555, 1451, 21, 1451, 555, 555, 555, 555, 555, 555, 1451, 1451, 555, 1451, 555, 555] ++ tail) = some tail from by
      intro tail
      rfl) suffix3148
  | decide +kernel

theorem ok_root_2_5_0_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.l.r T4_5.r.l T5_0.r.l suffix3148 = some suffix3149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.l.r T4_5.r.l T5_0.r.l ([1780835011308399830] ++ tail) = some tail from by
      intro tail
      rfl) suffix3149
  | decide +kernel

theorem ok_root_2_5_0_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.l.r T4_5.r.l T5_0.r.r suffix3149 = some suffix3150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.l.r T4_5.r.l T5_0.r.r ([1488796102241259518] ++ tail) = some tail from by
      intro tail
      rfl) suffix3150
  | decide +kernel

theorem ok_root_2_5_0_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.l.r T4_5.r.r T5_0.r.l suffix3150 = some suffix3183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.l T3_2.l.r T4_5.r.r T5_0.r.l ([0, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 555, 1451, 555, 555, 555, 555, 555, 555, 555] ++ tail) = some tail from by
      intro tail
      rfl) suffix3183
  | decide +kernel

theorem ok_root_2_5_0_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.l.r T4_5.r.r T5_0.r.r suffix3183 = some suffix3216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.l T3_2.l.r T4_5.r.r T5_0.r.r ([0, 555, 351, 555, 555, 351, 351, 555, 351, 351, 351, 555, 351, 351, 351, 351, 351, 555, 555, 555, 555, 555, 351, 555, 555, 555, 351, 555, 555, 351, 351, 555, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix3216
  | decide +kernel

theorem ok_root_2_5_0_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.l.l T4_5.r.l T5_0.r.l suffix3216 = some suffix3224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.l.l T4_5.r.l T5_0.r.l ([0, 1451, 1451, 1451, 1451, 1451, 1451, 1451] ++ tail) = some tail from by
      intro tail
      rfl) suffix3224
  | decide +kernel

theorem ok_root_2_5_0_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.l.l T4_5.r.l T5_0.r.r suffix3224 = some suffix3225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.l.l T4_5.r.l T5_0.r.r ([1290638707531606898] ++ tail) = some tail from by
      intro tail
      rfl) suffix3225
  | decide +kernel

theorem ok_root_2_5_0_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.l.l T4_5.r.r T5_0.r.l suffix3225 = some suffix3247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.l.l T4_5.r.r T5_0.r.l ([0, 1451, 1451, 1451, 1451, 1451, 1451, 1451, 555, 1451, 1451, 1451, 1451, 1451, 1451, 1451, 1451, 1451, 1451, 1451, 1451, 1451] ++ tail) = some tail from by
      intro tail
      rfl) suffix3247
  | decide +kernel

theorem ok_root_2_5_0_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.l.l T4_5.r.r T5_0.r.r suffix3247 = some suffix3280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.l.l T4_5.r.r T5_0.r.r ([0, 1451, 269579229775130622, 1451, 21, 1451, 1451, 555, 555, 1451, 367788619467663782, 1451, 21, 1451, 1451, 1451, 1451, 1451, 1451, 1451, 1451, 1451, 1451, 555, 555, 1451, 1451, 1451, 1451, 1451, 1451, 1451, 1451] ++ tail) = some tail from by
      intro tail
      rfl) suffix3280
  | decide +kernel

theorem ok_root_2_5_0_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.l.r T4_5.r.l T5_0.r.l suffix3280 = some suffix3301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.l.r T4_5.r.l T5_0.r.l ([0, 4608616405263833042, 1451, 1451, 351, 3680290873882142002, 351, 9, 1451, 4283869710389356178, 9, 3743253505303373162, 1451, 1451, 1451, 13, 9, 1451, 1451, 9, 1451] ++ tail) = some tail from by
      intro tail
      rfl) suffix3301
  | decide +kernel

theorem ok_root_2_5_0_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.l.r T4_5.r.l T5_0.r.r suffix3301 = some suffix3334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.l.r T4_5.r.l T5_0.r.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 9, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix3334
  | decide +kernel

theorem ok_root_2_5_0_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.l.r T4_5.r.r T5_0.r.l suffix3334 = some suffix3366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.r T2_5.l.r T3_2.l.r T4_5.r.r T5_0.r.l ([0, 1451, 555, 555, 555, 2991038396281168878, 555, 555, 555, 1451, 1451, 1451, 1451, 9, 1451, 2378197853641957926, 555, 1451, 1451, 1451, 555, 1451, 555, 555, 555, 1451, 1451, 1451, 1451, 1451, 1451, 555] ++ tail) = some tail from by
      intro tail
      rfl) suffix3366
  | decide +kernel

theorem ok_root_2_5_0_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.l.r T4_5.r.r T5_0.r.r suffix3366 = some suffix3399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.r T2_5.l.r T3_2.l.r T4_5.r.r T5_0.r.r ([0, 351, 351, 555, 351, 351, 351, 351, 351, 351, 351, 555, 351, 351, 351, 351, 351, 351, 351, 555, 351, 351, 351, 351, 351, 1451, 351, 555, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix3399
  | decide +kernel

theorem ok_root_2_5_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.l T4_5.r T5_0.r suffix3024 = some suffix3399 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_5.l T3_2.l T4_5.r T5_0.r suffix3025 = some suffix3399
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3125)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3085)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
            · exact ok_root_2_5_0_b3_b0
            · exact ok_root_2_5_0_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_2_5_0_b3_b2
            · exact ok_root_2_5_0_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
            · exact ok_root_2_5_0_b3_b4
            · exact ok_root_2_5_0_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3053)
            · exact ok_root_2_5_0_b3_b6
            · exact ok_root_2_5_0_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3086)
            · exact ok_root_2_5_0_b3_b8
            · exact ok_root_2_5_0_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3088)
            · exact ok_root_2_5_0_b3_b10
            · exact ok_root_2_5_0_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3090)
            · exact ok_root_2_5_0_b3_b12
            · exact ok_root_2_5_0_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3092)
            · exact ok_root_2_5_0_b3_b14
            · exact ok_root_2_5_0_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
            · exact ok_root_2_5_0_b3_b16
            · exact ok_root_2_5_0_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
            · exact ok_root_2_5_0_b3_b18
            · exact ok_root_2_5_0_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
            · exact ok_root_2_5_0_b3_b20
            · exact ok_root_2_5_0_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
            · exact ok_root_2_5_0_b3_b22
            · exact ok_root_2_5_0_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3224)
            · exact ok_root_2_5_0_b3_b24
            · exact ok_root_2_5_0_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_2_5_0_b3_b26
            · exact ok_root_2_5_0_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3301)
            · exact ok_root_2_5_0_b3_b28
            · exact ok_root_2_5_0_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3366)
            · exact ok_root_2_5_0_b3_b30
            · exact ok_root_2_5_0_b3_b31

theorem ok_root_2_5_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.r T4_5.l T5_0.l suffix3399 = some suffix3400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.r T4_5.l T5_0.l ([2729432071224577230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3400
  | decide +kernel

theorem ok_root_2_5_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.r T4_5.l T5_0.r suffix3400 = some suffix3401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_0.r.v) T1_4.l T2_5.l T3_2.r T4_5.l T5_0.r ([2567698308665224958] ++ tail) = some tail from by
      intro tail
      rfl) suffix3401
  | decide +kernel

theorem ok_root_2_5_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.r T4_5.r T5_0.l suffix3401 = some suffix3408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_0.l.v) T1_4.l T2_5.l T3_2.r T4_5.r T5_0.l ([0, 2423196926081738954, 1130611859628087018, 1837475377945064890, 3234939139046778914, 2496164357402048010, 2729758828243223714] ++ tail) = some tail from by
      intro tail
      rfl) suffix3408
  | decide +kernel

theorem ok_root_2_5_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.l T5_0.r.l suffix3409 = some suffix3410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.l T5_0.r.l ([1981931462104526078] ++ tail) = some tail from by
      intro tail
      rfl) suffix3410
  | decide +kernel

theorem ok_root_2_5_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.l T5_0.r.r suffix3410 = some suffix3423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.l T5_0.r.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix3423
  | decide +kernel

theorem ok_root_2_5_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.r T5_0.r.l suffix3423 = some suffix3424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.r T5_0.r.l ([5204584955681378] ++ tail) = some tail from by
      intro tail
      rfl) suffix3424
  | decide +kernel

theorem ok_root_2_5_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.r T5_0.r.r suffix3424 = some suffix3453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.l T4_5.r.r T5_0.r.r ([0, 555, 351, 555, 555, 351, 351, 555, 351, 6054943764322874, 351, 555, 555, 351, 351, 555, 351, 555, 351, 555, 555, 351, 351, 351, 351, 351, 351, 555, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix3453
  | decide +kernel

theorem ok_root_2_5_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.l T5_0.r.l suffix3453 = some suffix3454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.l T5_0.r.l ([2504023391471357198] ++ tail) = some tail from by
      intro tail
      rfl) suffix3454
  | decide +kernel

theorem ok_root_2_5_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.l T5_0.r.r suffix3454 = some suffix3455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.l T5_0.r.r ([2127194753268346878] ++ tail) = some tail from by
      intro tail
      rfl) suffix3455
  | decide +kernel

theorem ok_root_2_5_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.r T5_0.r.l suffix3455 = some suffix3456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.r T5_0.r.l ([526926855379352354] ++ tail) = some tail from by
      intro tail
      rfl) suffix3456
  | decide +kernel

theorem ok_root_2_5_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.r T5_0.r.r suffix3456 = some suffix3457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.l T3_2.r.r T4_5.r.r T5_0.r.r ([6176508434915150] ++ tail) = some tail from by
      intro tail
      rfl) suffix3457
  | decide +kernel

theorem ok_root_2_5_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.l T5_0.r.l suffix3457 = some suffix3458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.l T5_0.r.l ([2476985855041022306] ++ tail) = some tail from by
      intro tail
      rfl) suffix3458
  | decide +kernel

theorem ok_root_2_5_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.l T5_0.r.r suffix3458 = some suffix3487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.l T5_0.r.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix3487
  | decide +kernel

theorem ok_root_2_5_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.r T5_0.r.l suffix3487 = some suffix3488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.r T5_0.r.l ([1125905700207917658] ++ tail) = some tail from by
      intro tail
      rfl) suffix3488
  | decide +kernel

theorem ok_root_2_5_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.r T5_0.r.r suffix3488 = some suffix3521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_4.l.l T2_5.l.r T3_2.r.l T4_5.r.r T5_0.r.r ([0, 351, 351, 555, 351, 351, 351, 5470652680722114, 351, 351, 351, 4661825224086634, 351, 1459173992399046010, 351, 292742539020809346, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix3521
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
