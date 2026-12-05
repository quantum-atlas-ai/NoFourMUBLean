import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_06.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_1_4 : run_root_1_1 T5_4 suffix9032 = some suffix9087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_4 ([0, 0, 0, 5, 3443373518639601642, 5, 0, 847, 847, 847, 3645324126136047306, 3500936010269726842, 0, 3518383537814247306, 3415288999420449102, 3744095802834818386, 3554522122795620250, 2955693293428596742, 3896831626310587150, 3653008016845837858, 3788484381228668490, 3075567127145095974, 0, 4034791554219512858, 5, 3917434777288183814, 3871856816979711138, 3952202257839166594, 3853149415762039946, 3744754826592917170, 3485335245188227078, 4493553507453898942, 4168937530235818982, 3826689746369778698, 3925680084068865674, 0, 0, 3218537272019582982, 3645938960834277382, 4150167625873232318, 4015156291063255550, 3861497007268959442, 2911905649654505478, 3001361830650585094, 3933792662662418438, 4086202618555142590, 3101861194883784710, 3255088646115246086, 3961719776300748806, 4448011788016947230, 4222831738046386358, 1, 3781056805058007046, 3745212267055640582, 4456314137458249974] ++ tail) = some tail from by
      intro tail
      rfl) suffix9087
  | decide +kernel

theorem ok_root_1_1_5 : run_root_1_1 T5_5 suffix9087 = some suffix9087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9087
  | decide +kernel

theorem ok_root_1_1_6 : run_root_1_1 T5_6 suffix9087 = some suffix9087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9087
  | decide +kernel

theorem ok_root_1_1_7 : run_root_1_1 T5_7 suffix9087 = some suffix9087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9087
  | decide +kernel

theorem ok_root_1_1_8 : run_root_1_1 T5_8 suffix9087 = some suffix9087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9087
  | decide +kernel

theorem ok_root_1_1_9 : run_root_1_1 T5_9 suffix9087 = some suffix9087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9087
  | decide +kernel

theorem ok_root_1_1_10 : run_root_1_1 T5_10 suffix9087 = some suffix9087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9087
  | decide +kernel

theorem ok_root_1_1_11 : run_root_1_1 T5_11 suffix9087 = some suffix9087 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9087
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix6929 = some suffix9087 := by
  have h12 : allH [] run_root_1_1 suffix9087 = some suffix9087 := rfl
  have h11 := prepend (f := run_root_1_1) ok_root_1_1_11 h12
  have h10 := prepend (f := run_root_1_1) ok_root_1_1_10 h11
  have h9 := prepend (f := run_root_1_1) ok_root_1_1_9 h10
  have h8 := prepend (f := run_root_1_1) ok_root_1_1_8 h9
  have h7 := prepend (f := run_root_1_1) ok_root_1_1_7 h8
  have h6 := prepend (f := run_root_1_1) ok_root_1_1_6 h7
  have h5 := prepend (f := run_root_1_1) ok_root_1_1_5 h6
  have h4 := prepend (f := run_root_1_1) ok_root_1_1_4 h5
  have h3 := prepend (f := run_root_1_1) ok_root_1_1_3 h4
  have h2 := prepend (f := run_root_1_1) ok_root_1_1_2 h3
  have h1 := prepend (f := run_root_1_1) ok_root_1_1_1 h2
  have h0 := prepend (f := run_root_1_1) ok_root_1_1_0 h1
  exact h0

theorem ok_root_1_2 : run_root_1 T4_2 suffix9087 = some suffix9091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([0, 0, 4203098881838434258, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9091
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix9091 = some suffix9093 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([3109753142768036306, 3528508743091661218] ++ tail) = some tail from by
      intro tail
      rfl) suffix9093
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix9093 = some suffix9095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([2867220028669827482, 3137312749609031810] ++ tail) = some tail from by
      intro tail
      rfl) suffix9095
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix9095 = some suffix9096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([2615700212144128834] ++ tail) = some tail from by
      intro tail
      rfl) suffix9096
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix9096 = some suffix9096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9096
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix9096 = some suffix9096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9096
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix9096 = some suffix9096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9096
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix9096 = some suffix9099 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([1, 2839449204499894550, 2479541127518425094] ++ tail) = some tail from by
      intro tail
      rfl) suffix9099
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix9099 = some suffix9102 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([2776576976179564550, 3155196758527143942, 2731293899799285766] ++ tail) = some tail from by
      intro tail
      rfl) suffix9102
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix9102 = some suffix9114 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([3136178601796300910, 3037566159260702138, 0, 2354038795754944458, 1985223133639603706, 2696269117113665306, 2561011517554160246, 2228079654856454150, 0, 1247495147260711286, 2786873853109289870, 2768974251630018566] ++ tail) = some tail from by
      intro tail
      rfl) suffix9114
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix31 = some suffix9114 := by
  have h12 : allH [] run_root_1 suffix9114 = some suffix9114 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_6.v).add T3_2.v).add v.v) T1_5 T2_6 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix9114 = some suffix9259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([0, 3618927181483616386, 4608628848362527170, 4455946789133411362, 4607507699910669722, 0, 4483821548066575850, 0, 4060042907300664778, 5, 4186029528172205218, 4059937414674650266, 4384733354759558202, 4564807220339937926, 4375576708321907358, 0, 4077679013579986850, 3960620513419597642, 3861127776614488258, 3780177263954237530, 4176520882895722170, 4059506345961854578, 3950909670100572186, 3860995921428879290, 3978450271477962458, 3816100653986486194, 4240310080253203994, 3978757962658223986, 4510368088834708730, 4357236759721940170, 4185633583660013242, 4077626254562432634, 0, 3861576420299904778, 5, 3717214770089170954, 5, 5, 3960497437172307514, 3879502926850299410, 3798077390815500154, 3735150072682256194, 3915452567487780538, 5, 5, 5, 4096141995695674858, 3970014715031066066, 3879705082043832114, 5, 4222119846252385450, 4096018945243354274, 3978599745005295178, 3888589239352301090, 4077837420840621514, 5, 3888492542315992786, 5, 3600525748433065866, 4411157084767932846, 0, 4357052162514096950, 4221988034108724014, 4519674484466364710, 0, 4302357961705002418, 4194412196618311018, 4067673578965833562, 3977816996258518786, 4068390400082056762, 3905996802117080890, 4482189883326076026, 4365294093547344946, 4229363558762157698, 4121593715384915490, 4564200307277534102, 4528206660505703222, 4320442737515042178, 4212488167728616778, 4032405617837610562, 4510033966950207966, 4500230721671025674, 4401358135059551182, 0, 4086431264331011378, 3996464739109573906, 3896928038985668290, 3834035896609412746, 4014417487499105818, 3960444583497700866, 3861075077793584914, 5, 4248367534622905334, 4149437782005126086, 4031767927567947226, 3950900960485709218, 4393124931366294294, 4267068002215662350, 4104507235441317154, 4014531905545311490, 4194834357325665506, 3987439895919466018, 3933458195825038858, 4501088340531073382, 4483144310941823230, 4284422762853831582, 4185493010227663742, 4104384073051411786, 4059435960474015018, 3816452377641227818, 4610018468010587418, 0, 4150378584894084594, 5, 4609983876696142438, 4456782187462660726, 4276338894804358282, 4150220401634448514, 5, 4574148379180798462, 0, 4600888810967265582, 4609438579456750262, 4537196302152528182, 0, 4591855223714345150, 4573823233295503454, 4465349651070980774, 4330259125804995246, 4194931148624762050, 4122891043853046962, 4528250675716608206, 4510297850034335838, 4610115801033584702, 4556037378476871686, 1, 0, 3636968099414021338, 3537659878715692634, 5, 3861585200144192414, 3717522556362692106, 3925277387083748402, 4213279498986328070, 3002197604554511898] ++ tail) = some tail from by
      intro tail
      rfl) suffix9259
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix9259 = some suffix9391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0, 3724484479517214746, 0, 0, 3644805246582004034, 3788362114846955858, 3716550742710950114, 3789351477206587530, 3870126197182568410, 3707697363314284818, 0, 5, 3662696594488170634, 5, 3717364191917512762, 5, 3789184480573396890, 3726239570262497122, 3644831626396965050, 5, 5, 5, 3537166825378814106, 5, 0, 3895991298322077914, 3815260662041417834, 3949893859693041626, 4076733546138441538, 3986885759524148986, 3815330996367136898, 4265366036238308906, 4148606577177269730, 3976853936354105282, 0, 3743458077383333906, 3689621512714721234, 3616961369368172898, 3572215575386003714, 3734754300178470890, 5, 3869172019488626562, 3797387018393098034, 17, 3896989594406622914, 3825090252784014994, 3734521203872766002, 3671677439966189554, 3825090286959204130, 5, 5, 4049782369010324906, 3959916990184822130, 3869136869476276082, 3788362244140570418, 3932965683612096130, 3888052755356456546, 3752689594106124154, 3769520296026634394, 3896324996397537146, 3681106765719541498, 0, 4131880453109978722, 0, 3915953626643699522, 5, 4023837948221855290, 3924802651153241626, 3825450617367697306, 3744473716386436970, 5, 21, 4249589726924772394, 4006192693603472874, 3726827951044433810, 0, 4284721666338067690, 4050120794842339010, 4509558943978099446, 4256780972072113466, 0, 4167724721539912914, 4059726188468245690, 3942210231232108178, 3852278890349205098, 3978529470792341002, 3924547753526433274, 3762250895312557826, 4374617960765985510, 4257664996382610134, 4121941135255934242, 4014065747385914626, 4113461701121152258, 4059506380707468522, 3924028904582420050, 3879115959163688506, 4609772650686861782, 4465657334022017510, 21, 4168111526302979114, 21, 4510508835722858502, 4402466330834702342, 4582065044262490502, 4420067261759361446, 4095684736993727602, 4607796825846650178, 0, 3770782959817201698, 3680913200125056994, 3932301579067070234, 3824522939571640042, 3942702520341632522, 4311373734368777226, 4149463921310307354, 3852542721642206602, 0, 3483484492843194202, 3744183489021351298, 3662889761204344586, 5, 3727004233589855746, 5, 3582906285638555442, 5, 4113936115390485134, 3961007100364067582, 3888623784705397986, 3762795570851222810, 3780634489521182058, 3609453521461581434, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9391
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix9391 = some suffix9395 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 4023185883522930450, 0, 3726555341324818082] ++ tail) = some tail from by
      intro tail
      rfl) suffix9395
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix9395 = some suffix9395 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9395
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix9395 = some suffix9395 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9395
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix9395 = some suffix9397 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 3627607730115581922] ++ tail) = some tail from by
      intro tail
      rfl) suffix9397
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix9397 = some suffix9480 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([0, 3546560469078532102, 0, 0, 4609524408426467390, 4608758426838414038, 4501120781966644706, 4050409328125370374, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 4609013178218222674, 63, 63, 63, 4446392539784245254, 4609743580045832982, 0, 5, 5, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 5, 4167688391724373050, 0, 3163930920845164550, 1, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 1, 4132432843438686214, 0, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 3173879824187922450, 2281771562369662982, 3717373032282214406, 4529347881844347558, 0, 3011407606586546250] ++ tail) = some tail from by
      intro tail
      rfl) suffix9480
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix9480 = some suffix9483 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([0, 2606312132830035974, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9483
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix9483 = some suffix9485 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([161661180651573254, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9485
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix9485 = some suffix9487 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 2849900105285046278] ++ tail) = some tail from by
      intro tail
      rfl) suffix9487
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix9487 = some suffix9487 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9487
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix9487 = some suffix9489 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9489
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix9114 = some suffix9489 := by
  have h12 : allH [] run_root_2 suffix9489 = some suffix9489 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_6.v).add T3_3.v).add v.v) T1_5 T2_6 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix9489 = some suffix9491 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([3636722099361421906, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9491
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix9491 = some suffix9493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([0, 3712144165778233826] ++ tail) = some tail from by
      intro tail
      rfl) suffix9493
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix9493 = some suffix9493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9493
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix9493 = some suffix9493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9493
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix9493 = some suffix9493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9493
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix9493 = some suffix9498 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([0, 4518361038424381642, 3537456743892130370, 4419334991259901022, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9498
  | decide +kernel

noncomputable def run_root_3_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_6.v).add T3_3.v).add T4_6.v).add v.v) T1_5 T2_6 T3_3 T4_6 v

theorem ok_root_3_6_0 : run_root_3_6 T5_0 suffix9498 = some suffix9502 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_6 T5_0 ([0, 3906214854383689734, 3172788302485413894, 3424717065270534150] ++ tail) = some tail from by
      intro tail
      rfl) suffix9502
  | decide +kernel

theorem ok_root_3_6_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_6.l T3_3.l T4_6.l T5_1.l suffix9503 = some suffix9584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_6.l T3_3.l T4_6.l T5_1.l ([0, 4608424055019647822, 4608907934062360106, 4230174952480473094, 0, 63, 63, 63, 63, 4608388836346549078, 351, 63, 63, 4401016957727523422, 63, 63, 63, 4364882590412530310, 4608314301433541566, 3995473432536564014, 63, 4608925174363575394, 4609285732178515490, 63, 63, 4608828387292427370, 4609206524400129586, 1375, 63, 4608863816418645178, 4437243606710026598, 63, 4608432868359607078, 4608767025060918466, 4410129632789299606, 4608556142401811174, 4608102860160541638, 4608617508307089034, 4418916963994984454, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 4608182334293685190, 695, 695, 695, 695, 695, 695, 4608740383429407858, 4609136104116434490, 1375, 1375, 695, 695, 695, 695, 21, 4608661437601789130, 4383002464729039294, 1375, 21, 21, 695, 695, 4608235669020816498, 4608051449577689142, 4607848529259066578, 4607629116795191534, 4609136426768162934, 4609541123793843078, 4608889998682915054, 4609329871440483302, 4608626845901836830] ++ tail) = some tail from by
      intro tail
      rfl) suffix9584
  | decide +kernel

theorem ok_root_3_6_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_6.l T3_3.l T4_6.l T5_1.r suffix9584 = some suffix9712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_6.l T3_3.l T4_6.l T5_1.r ([0, 4141061612465297666, 5, 0, 63, 63, 63, 63, 351, 351, 63, 63, 63, 63, 63, 63, 4608749604497176002, 351, 63, 63, 4609663877855164418, 5, 63, 63, 4609611049740736538, 351, 63, 63, 5, 63, 63, 4609127578589279866, 5, 63, 63, 0, 63, 351, 63, 1387, 63, 5, 63, 1387, 63, 4106052504108669858, 5, 4510127834357832074, 3925126401425939306, 0, 351, 351, 351, 351, 695, 1387, 695, 695, 1387, 1387, 1375, 1387, 695, 1387, 695, 1387, 4609567009121007666, 4537940371572791858, 1375, 1375, 4609522977082841162, 4610006649967516274, 695, 1375, 4609039574717871746, 4609435316867143770, 4608899043522360594, 1387, 4608960366922716818, 4609382488735946866, 1375, 1387, 0, 351, 1387, 351, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 1387, 4222978779900812202, 1387, 3881211154512485782, 4295097834803305478, 4043129454803819830, 1387, 1387, 5, 1387, 1387, 4465663115752643130, 5, 1387, 1387, 4221528735779657554, 4509548521371735082, 3816636241055586314, 4590366388287182722, 3996559868625426850, 4608562278449918994, 4095586730361493634, 4429810777683138298, 5, 4465584058549672226, 4609848986206148410, 4087748448785275442, 4483221187639383306, 4609066744471065906, 4132116372173887562] ++ tail) = some tail from by
      intro tail
      rfl) suffix9712
  | decide +kernel

theorem ok_root_3_6_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_6.l T3_3.l T4_6.r T5_1.l suffix9712 = some suffix9846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_6.l T3_3.l T4_6.r T5_1.l ([0, 3280311735690764294, 0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 1375, 63, 63, 0, 63, 63, 63, 63, 63, 63, 63, 3406148573780705286, 0, 695, 63, 695, 63, 695, 695, 695, 695, 695, 63, 1375, 63, 695, 695, 695, 695, 1375, 1375, 1375, 63, 695, 695, 695, 695, 1375, 1375, 1375, 63, 695, 695, 1375, 695, 1, 0, 1375, 63, 63, 695, 695, 1375, 1375, 63, 1375, 695, 1375, 1375, 63, 1375, 1375, 1375, 1375, 63, 1375, 3460183557364621318, 1, 1, 3581415683723919366, 1, 1, 4312409556712185862, 1, 3852488189447069702, 0, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 21, 1375, 3614647021125828614, 1, 4077387211309957126, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix9846
  | decide +kernel

theorem ok_root_3_6_1_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.l suffix9847 = some suffix9880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix9880
  | decide +kernel

theorem ok_root_3_6_1_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.r suffix9880 = some suffix9905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.r ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 3620354455561576014, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix9905
  | decide +kernel

theorem ok_root_3_6_1_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.l suffix9905 = some suffix9929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.l ([0, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix9929
  | decide +kernel

theorem ok_root_3_6_1_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.r suffix9929 = some suffix9930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.r ([2003477118307517954] ++ tail) = some tail from by
      intro tail
      rfl) suffix9930
  | decide +kernel

theorem ok_root_3_6_1_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.l suffix9930 = some suffix9963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.l ([0, 63, 63, 63, 63, 695, 695, 695, 695, 63, 63, 63, 63, 695, 695, 695, 63, 63, 63, 63, 63, 695, 1375, 695, 1375, 63, 63, 63, 63, 695, 1375, 1375, 1375] ++ tail) = some tail from by
      intro tail
      rfl) suffix9963
  | decide +kernel

theorem ok_root_3_6_1_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.r suffix9963 = some suffix9996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.r ([0, 63, 1387, 63, 63, 1375, 1387, 1375, 1375, 63, 1387, 63, 63, 1387, 1387, 1375, 1387, 1375, 1387, 63, 1375, 1375, 1387, 1375, 1375, 63, 1387, 63, 63, 1375, 1387, 1375, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix9996
  | decide +kernel

theorem ok_root_3_6_1_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.l suffix9996 = some suffix10029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.l ([0, 63, 63, 63, 63, 695, 63, 1375, 1375, 63, 63, 63, 63, 63, 63, 1375, 63, 63, 63, 63, 63, 1375, 1375, 1375, 1375, 63, 63, 63, 63, 1375, 63, 1375, 63] ++ tail) = some tail from by
      intro tail
      rfl) suffix10029
  | decide +kernel

theorem ok_root_3_6_1_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.r suffix10029 = some suffix10058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.r ([0, 63, 63, 63, 1375, 1375, 1375, 1375, 63, 63, 63, 63, 1387, 63, 1375, 63, 63, 63, 1375, 1375, 1375, 1375, 63, 63, 63, 63, 1375, 63, 1375] ++ tail) = some tail from by
      intro tail
      rfl) suffix10058
  | decide +kernel

theorem ok_root_3_6_1_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.l suffix10058 = some suffix10059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.l ([3951173227728777222] ++ tail) = some tail from by
      intro tail
      rfl) suffix10059
  | decide +kernel

theorem ok_root_3_6_1_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.r suffix10059 = some suffix10060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.r ([3798693143122023706] ++ tail) = some tail from by
      intro tail
      rfl) suffix10060
  | decide +kernel

theorem ok_root_3_6_1_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.l suffix10060 = some suffix10061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.l ([2758141555538763782] ++ tail) = some tail from by
      intro tail
      rfl) suffix10061
  | decide +kernel

theorem ok_root_3_6_1_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.r suffix10061 = some suffix10062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.r ([2677561499971830126] ++ tail) = some tail from by
      intro tail
      rfl) suffix10062
  | decide +kernel

theorem ok_root_3_6_1_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.l suffix10062 = some suffix10063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.l ([3996328940809277570] ++ tail) = some tail from by
      intro tail
      rfl) suffix10063
  | decide +kernel

theorem ok_root_3_6_1_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.r suffix10063 = some suffix10092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.r ([0, 63, 1387, 63, 63, 1387, 1387, 1387, 1387, 1387, 63, 1387, 1387, 1387, 1387, 1387, 1387, 63, 63, 1387, 1387, 1387, 1387, 4608433658263917526, 63, 1387, 1387, 1387, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix10092
  | decide +kernel

theorem ok_root_3_6_1_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.l suffix10092 = some suffix10093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.l ([2839339242815697086] ++ tail) = some tail from by
      intro tail
      rfl) suffix10093
  | decide +kernel

theorem ok_root_3_6_1_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.r suffix10093 = some suffix10106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.r ([0, 63, 63, 63, 1387, 63, 1387, 63, 63, 63, 1387, 63, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix10106
  | decide +kernel

theorem ok_root_3_6_1_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.l suffix10106 = some suffix10107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.l ([3868418896264433822] ++ tail) = some tail from by
      intro tail
      rfl) suffix10107
  | decide +kernel

theorem ok_root_3_6_1_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.r suffix10107 = some suffix10108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.l.l T4_6.r.l T5_1.r.r ([3953001597776173146] ++ tail) = some tail from by
      intro tail
      rfl) suffix10108
  | decide +kernel

theorem ok_root_3_6_1_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.l suffix10108 = some suffix10109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.l ([3808798784450068486] ++ tail) = some tail from by
      intro tail
      rfl) suffix10109
  | decide +kernel

theorem ok_root_3_6_1_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.r suffix10109 = some suffix10110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.l.l T4_6.r.r T5_1.r.r ([4134303118387057850] ++ tail) = some tail from by
      intro tail
      rfl) suffix10110
  | decide +kernel

theorem ok_root_3_6_1_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.l suffix10110 = some suffix10143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.l ([0, 1375, 1375, 1375, 63, 1375, 1375, 1375, 1375, 1375, 1375, 63, 63, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 4609400145720194354, 4609795887844284218, 1375, 1375, 1375, 1375, 1375, 1375] ++ tail) = some tail from by
      intro tail
      rfl) suffix10143
  | decide +kernel

theorem ok_root_3_6_1_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.r suffix10143 = some suffix10144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.l.r T4_6.r.l T5_1.r.r ([4025864669418755346] ++ tail) = some tail from by
      intro tail
      rfl) suffix10144
  | decide +kernel

theorem ok_root_3_6_1_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.l suffix10144 = some suffix10175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.l ([0, 63, 63, 1375, 63, 1375, 1375, 1375, 1375, 63, 63, 63, 63, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375, 1375] ++ tail) = some tail from by
      intro tail
      rfl) suffix10175
  | decide +kernel

theorem ok_root_3_6_1_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.r suffix10175 = some suffix10176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.l T3_3.l.r T4_6.r.r T5_1.r.r ([3989950229155280426] ++ tail) = some tail from by
      intro tail
      rfl) suffix10176
  | decide +kernel

theorem ok_root_3_6_1_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.l suffix10176 = some suffix10177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.l ([4609375192001917134] ++ tail) = some tail from by
      intro tail
      rfl) suffix10177
  | decide +kernel

theorem ok_root_3_6_1_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.r suffix10177 = some suffix10178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.l.l T4_6.r.l T5_1.r.r ([4078346336540300762] ++ tail) = some tail from by
      intro tail
      rfl) suffix10178
  | decide +kernel

theorem ok_root_3_6_1_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.l suffix10178 = some suffix10179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.l ([3555673891115917318] ++ tail) = some tail from by
      intro tail
      rfl) suffix10179
  | decide +kernel

theorem ok_root_3_6_1_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.r suffix10179 = some suffix10180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.l.l T4_6.r.r T5_1.r.r ([4430085470520627206] ++ tail) = some tail from by
      intro tail
      rfl) suffix10180
  | decide +kernel

theorem ok_root_3_6_1_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.l suffix10180 = some suffix10181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.l ([4609111180211597678] ++ tail) = some tail from by
      intro tail
      rfl) suffix10181
  | decide +kernel

theorem ok_root_3_6_1_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.r suffix10181 = some suffix10182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.l.r T4_6.r.l T5_1.r.r ([4384476718857983498] ++ tail) = some tail from by
      intro tail
      rfl) suffix10182
  | decide +kernel

theorem ok_root_3_6_1_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.l suffix10182 = some suffix10183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.l.v) T1_5.l.r T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.l ([3681589936858529798] ++ tail) = some tail from by
      intro tail
      rfl) suffix10183
  | decide +kernel

theorem ok_root_3_6_1_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.r suffix10183 = some suffix10184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_6.r.r.v).add T5_1.r.r.v) T1_5.l.r T2_6.l.r T3_3.l.r T4_6.r.r T5_1.r.r ([4610079904367964326] ++ tail) = some tail from by
      intro tail
      rfl) suffix10184
  | decide +kernel

theorem ok_root_3_6_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.l.v).add T4_6.r.v).add T5_1.r.v) T1_5.l T2_6.l T3_3.l T4_6.r T5_1.r suffix9846 = some suffix10184 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_3.l T4_6.r T5_1.r suffix9847 = some suffix10184
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10106)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10058)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9930)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9905)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9880)
            · exact ok_root_3_6_1_b3_b0
            · exact ok_root_3_6_1_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9929)
            · exact ok_root_3_6_1_b3_b2
            · exact ok_root_3_6_1_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9963)
            · exact ok_root_3_6_1_b3_b4
            · exact ok_root_3_6_1_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10029)
            · exact ok_root_3_6_1_b3_b6
            · exact ok_root_3_6_1_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10062)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10060)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10059)
            · exact ok_root_3_6_1_b3_b8
            · exact ok_root_3_6_1_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10061)
            · exact ok_root_3_6_1_b3_b10
            · exact ok_root_3_6_1_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10063)
            · exact ok_root_3_6_1_b3_b12
            · exact ok_root_3_6_1_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10093)
            · exact ok_root_3_6_1_b3_b14
            · exact ok_root_3_6_1_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10176)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10110)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10107)
            · exact ok_root_3_6_1_b3_b16
            · exact ok_root_3_6_1_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10109)
            · exact ok_root_3_6_1_b3_b18
            · exact ok_root_3_6_1_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
            · exact ok_root_3_6_1_b3_b20
            · exact ok_root_3_6_1_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10175)
            · exact ok_root_3_6_1_b3_b22
            · exact ok_root_3_6_1_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10180)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10177)
            · exact ok_root_3_6_1_b3_b24
            · exact ok_root_3_6_1_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10179)
            · exact ok_root_3_6_1_b3_b26
            · exact ok_root_3_6_1_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10181)
            · exact ok_root_3_6_1_b3_b28
            · exact ok_root_3_6_1_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10183)
            · exact ok_root_3_6_1_b3_b30
            · exact ok_root_3_6_1_b3_b31

theorem ok_root_3_6_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_6.l T3_3.r T4_6.l T5_1.l suffix10184 = some suffix10224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.l.v) T1_5.l T2_6.l T3_3.r T4_6.l T5_1.l ([0, 4608379850486445802, 4607689718843482150, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 0, 695, 695, 695, 695, 4607268339467190694, 4454066615266140862, 4609153790557520962, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix10224
  | decide +kernel

theorem ok_root_3_6_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_6.l T3_3.r T4_6.l T5_1.r suffix10224 = some suffix10351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.l.v).add T5_1.r.v) T1_5.l T2_6.l T3_3.r T4_6.l T5_1.r ([0, 4608986917516966394, 4258313376792321142, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 1387, 695, 695, 695, 695, 695, 695, 695, 4610006572565928618, 695, 695, 695, 21, 695, 695, 21, 21, 695, 1387, 21, 695, 695, 0, 1387, 3971309354618986262, 1387, 1387, 4403417158344777286, 4034544320982818814, 1387, 1387, 1387, 1387, 1387, 1387, 4609584763710290778, 4294843005451377998, 1387, 1387, 4376241655343225990, 4097286879081143758, 1387, 1387, 4475426245458271502, 4421774544155450870, 4025853746490646502, 4564742187228600978, 4267821365173689330, 1387, 1387, 21, 4339949207537327214, 4609927751024098034, 1387, 21, 4609532274009046438, 0, 695, 695, 695, 695, 695, 695, 695, 21, 695, 695, 695, 695, 695, 21, 695, 695, 4608833834150521554, 4608050795802662882, 4311486266781735506, 0, 21, 4608327512282936914, 695, 1387, 695, 21, 695, 695, 21, 4049033109236630078, 1387, 21, 4418213834982064934, 21, 21, 21, 1387, 695, 21, 21, 21, 21, 4608601795252991990, 0, 21, 695, 695, 21, 4608363571104373218, 4609708076718167954, 4439108117900303106, 21, 4610271051094735770, 4608820316331390338, 4465215472693942450, 21, 4609172159078881570] ++ tail) = some tail from by
      intro tail
      rfl) suffix10351
  | decide +kernel

theorem ok_root_3_6_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_6.l T3_3.r T4_6.r T5_1.l suffix10351 = some suffix10448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_3.r.v).add T4_6.r.v).add T5_1.l.v) T1_5.l T2_6.l T3_3.r T4_6.r T5_1.l ([0, 3536506577914273798, 0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 2919935993201909766, 0, 695, 695, 1375, 695, 695, 695, 695, 695, 1375, 695, 695, 695, 1375, 1375, 695, 695, 1375, 1375, 695, 1375, 695, 1375, 3689474887571480582, 4608024444038185914, 3797614606722003422, 3734151000062418950, 2964646989316915206, 3913943055562391558, 3081525040964755462, 3969405720476262406, 0, 1375, 695, 1375, 1375, 695, 695, 1375, 695, 21, 1375, 1375, 1375, 695, 21, 695, 1375, 1375, 1375, 1375, 1375, 21, 1, 4240075360825982982, 4609180406214885614, 3717723479255605254, 4194199223591051270, 1, 4338081177771483142, 3527895425776803846] ++ tail) = some tail from by
      intro tail
      rfl) suffix10448
  | decide +kernel

theorem ok_root_3_6_1_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.r.l T4_6.r.l T5_1.r.l suffix10449 = some suffix10482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_1.r.l.v) T1_5.l.l T2_6.l.l T3_3.r.l T4_6.r.l T5_1.r.l ([0, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695, 695] ++ tail) = some tail from by
      intro tail
      rfl) suffix10482
  | decide +kernel

theorem ok_root_3_6_1_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.r.l T4_6.r.l T5_1.r.r suffix10482 = some suffix10515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.l.l.v).add T3_3.r.l.v).add T4_6.r.l.v).add T5_1.r.r.v) T1_5.l.l T2_6.l.l T3_3.r.l T4_6.r.l T5_1.r.r ([0, 1375, 1387, 1375, 1375, 695, 1387, 695, 1387, 1387, 1387, 1375, 1387, 695, 1387, 695, 1387, 1375, 1387, 1375, 1375, 1375, 1387, 1375, 1375, 1375, 1387, 1375, 1375, 1387, 1387, 1375, 1387] ++ tail) = some tail from by
      intro tail
      rfl) suffix10515
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
