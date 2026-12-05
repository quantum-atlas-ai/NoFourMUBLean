import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_10.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_2 : run_root_9 T4_2 suffix9738 = some suffix11167 := by
  have h12 : allH [] run_root_9_2 suffix11167 = some suffix11167 := rfl
  have h11 := prepend (f := run_root_9_2) ok_root_9_2_11 h12
  have h10 := prepend (f := run_root_9_2) ok_root_9_2_10 h11
  have h9 := prepend (f := run_root_9_2) ok_root_9_2_9 h10
  have h8 := prepend (f := run_root_9_2) ok_root_9_2_8 h9
  have h7 := prepend (f := run_root_9_2) ok_root_9_2_7 h8
  have h6 := prepend (f := run_root_9_2) ok_root_9_2_6 h7
  have h5 := prepend (f := run_root_9_2) ok_root_9_2_5 h6
  have h4 := prepend (f := run_root_9_2) ok_root_9_2_4 h5
  have h3 := prepend (f := run_root_9_2) ok_root_9_2_3 h4
  have h2 := prepend (f := run_root_9_2) ok_root_9_2_2 h3
  have h1 := prepend (f := run_root_9_2) ok_root_9_2_1 h2
  have h0 := prepend (f := run_root_9_2) ok_root_9_2_0 h1
  exact h0

theorem ok_root_9_3 : run_root_9 T4_3 suffix11167 = some suffix11231 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([0, 0, 0, 13, 3092222527995808170, 13, 2786452742256839330, 2624120845699820290, 0, 1715251339956170150, 3381143396391833046, 0, 13, 2894020163590524158, 2894275250707000518, 2507761942887788542, 2958288832571751242, 0, 3742886009950576646, 0, 0, 0, 5, 0, 2778023333764011178, 2580136671550904010, 3029994568790312522, 5, 2148213447925077602, 5, 2894258926356798290, 3389741578688408074, 5, 2634092059262196730, 0, 1822684334755158482, 5, 5, 0, 2372856052221073730, 2795503922798569506, 2282300274121833122, 13, 1345984299656026546, 1904991863833557194, 1044383243853372330, 1886344146354317898, 2768262826882506102, 3056308080546138810, 2615025686599360062, 2885056945530448674, 5, 2336765681347272134, 1579454392124317126, 2183150712808091006, 2300369470796864426, 1661094968061599534, 5, 0, 5, 2578558901133778206, 2993354631754776574, 3074551409702608582, 2237015112579817174] ++ tail) = some tail from by
      intro tail
      rfl) suffix11231
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix11231 = some suffix11251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([3309120988067331102, 0, 0, 4276030638055756022, 3825881382027939846, 4374916522015985758, 1, 3798675083490304006, 3519645385970106374, 0, 4284580509591277782, 3942702658628464646, 4005163758136595490, 3833424414562951174, 4527216526817816582, 4203586204802748998, 3951454805570629638, 4265708895898440158, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11251
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix11251 = some suffix11278 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 5, 4168541689725588014, 5, 4168498078460301318, 3825916600364569810, 4348580241980002662, 3853526651572852202, 4123189716474401510, 4132416556255236102, 4150764733575730126, 0, 3762795570851222810, 3961007100364067582, 5, 3609453521461581434, 3888623784705397986, 3662889761204344586, 3582906285638555442, 3780634489521182058, 5, 5, 4113936115390485134, 3744183489021351298, 3727004233589855746, 3483484492843194202, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11278
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix11278 = some suffix11281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([0, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix11281
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix11281 = some suffix11281 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11281
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix11281 = some suffix11283 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([2345791346149190814, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix11283
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix11283 = some suffix11285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([0, 1206346572743806178] ++ tail) = some tail from by
      intro tail
      rfl) suffix11285
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix11285 = some suffix11285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11285
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix11285 = some suffix11285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11285
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix9733 = some suffix11285 := by
  have h12 : allH [] run_root_9 suffix11285 = some suffix11285 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix11285 = some suffix11428 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 0, 2065621714844880206, 2344818503814745222, 13, 13, 764754726790770686, 1327677888784412502, 1957997118285941974, 1453378456629988950, 2650904948667165982, 13, 1849919669350084606, 2291263490237361566, 1750554459267649214, 2435624968934955754, 2444738892910032586, 2471445025670558006, 2551538324442894342, 0, 0, 988585561714561022, 1443905304887595006, 1524847812666785790, 1975505742603005726, 2056385818068217430, 97875589328621566, 421959382684024830, 719464272065966078, 845322765649489918, 2226890698580426750, 2515542011081273342, 2425425900898488062, 1453221368124260350, 1336021756989730814, 0, 2542915314952219694, 1885904340655074838, 2237013587441183774, 2722980135176088758, 13, 13, 13, 2201090343705251614, 2435154378641206478, 2435154379319570054, 2092722478024207918, 13, 0, 2625040215986665106, 2633438058958688262, 1, 1, 0, 0, 2002466618721992702, 2371848898232987198, 1318495472948273150, 2434425614258675422, 2704939348831059798, 2822129696216153822, 2596721016429538958, 1867657799564337150, 5, 1741389523655032830, 0, 0, 3353073351686619142, 0, 3654023188218970118, 3307747436631040006, 3491256593886044166, 0, 3952631991673896966, 4611180783250453382, 3502105478225764358, 4529932452697149446, 0, 3745212267055640582, 3826689746369778698, 4456314137458249974, 3788484381228668490, 3925680084068865674, 0, 4222831738046386358, 4015156291063255550, 3781056805058007046, 4086202618555142590, 4448011788016947230, 3861497007268959442, 3001361830650585094, 3255088646115246086, 3645938960834277382, 1, 3933792662662418438, 3961719776300748806, 4150167625873232318, 2911905649654505478, 3101861194883784710, 3218537272019582982, 0, 3653008016845837858, 3554522122795620250, 3896831626310587150, 3744095802834818386, 3518383537814247306, 2955693293428596742, 3415288999420449102, 0, 3853149415762039946, 4168937530235818982, 3744754826592917170, 3871856816979711138, 4493553507453898942, 3952202257839166594, 5, 3485335245188227078, 3917434777288183814, 4034791554219512858, 0, 3500936010269726842, 3645324126136047306, 5, 5, 0, 887, 415, 415, 3443373518639601642, 0, 3075567127145095974, 0, 0, 4187586867773839218, 0, 3736876447940220818, 3380639559673976970, 3066234471798106106, 2885810613588597170, 3263967863848835362, 1589722947087719282, 1481110841305602826] ++ tail) = some tail from by
      intro tail
      rfl) suffix11428
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix11428 = some suffix11447 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 1957649673475623610, 1390605138367437178, 5, 1498159366968627014, 2479776959356234830, 2038802427514386738, 1742080239216882590, 2146484327818473470, 2750692226913560570, 0, 2562544441554377042, 3382137580068804762, 17, 1787197140506778146, 2309447442715646266, 8496456516394054, 926790735766755954, 7682758319970914] ++ tail) = some tail from by
      intro tail
      rfl) suffix11447
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_10.v) T1_7 T2_10 L3 L4 L5 suffix0 = some suffix11447 := by
  have h12 : allH [] run_root suffix11447 = some suffix11447 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_10
