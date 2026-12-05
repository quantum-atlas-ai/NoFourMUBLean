import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_05.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_10_9 : run_root_10_10 T5_9 suffix4370 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_9 ([0, 0, 4484274617001591614, 2957678968689969754, 0, 2894862546545272394, 2429240628853340162, 0, 159, 159, 9, 9, 2471400666902530850, 3962222096597347322, 0, 4610996363194967738, 4547386584073841002, 9, 4196779082284027142, 0, 0, 764110742511246258, 2480349961408204254, 2515990859101745150, 0, 3907259711213955770, 3925925019545603470, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_10_10_10 : run_root_10_10 T5_10 suffix4399 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_10_10_11 : run_root_10_10 T5_11 suffix4399 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix2241 = some suffix4399 := by
  have h12 : allH [] run_root_10_10 suffix4399 = some suffix4399 := rfl
  have h11 := prepend (f := run_root_10_10) ok_root_10_10_11 h12
  have h10 := prepend (f := run_root_10_10) ok_root_10_10_10 h11
  have h9 := prepend (f := run_root_10_10) ok_root_10_10_9 h10
  have h8 := prepend (f := run_root_10_10) ok_root_10_10_8 h9
  have h7 := prepend (f := run_root_10_10) ok_root_10_10_7 h8
  have h6 := prepend (f := run_root_10_10) ok_root_10_10_6 h7
  have h5 := prepend (f := run_root_10_10) ok_root_10_10_5 h6
  have h4 := prepend (f := run_root_10_10) ok_root_10_10_4 h5
  have h3 := prepend (f := run_root_10_10) ok_root_10_10_3 h4
  have h2 := prepend (f := run_root_10_10) ok_root_10_10_2 h3
  have h1 := prepend (f := run_root_10_10) ok_root_10_10_1 h2
  have h0 := prepend (f := run_root_10_10) ok_root_10_10_0 h1
  exact h0

noncomputable def run_root_10_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_5.v).add T3_10.v).add T4_11.v).add v.v) T1_6 T2_5 T3_10 T4_11 v

theorem ok_root_10_11_0 : run_root_10_11 T5_0 suffix4399 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_10_11_1 : run_root_10_11 T5_1 suffix4399 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_10_11_2 : run_root_10_11 T5_2 suffix4399 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_10_11_3 : run_root_10_11 T5_3 suffix4399 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_10_11_4 : run_root_10_11 T5_4 suffix4399 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_10_11_5 : run_root_10_11 T5_5 suffix4399 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_10_11_6 : run_root_10_11 T5_6 suffix4399 = some suffix4400 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_6 ([746611124948172806] ++ tail) = some tail from by
      intro tail
      rfl) suffix4400
  | decide +kernel

theorem ok_root_10_11_7 : run_root_10_11 T5_7 suffix4400 = some suffix4453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_7 ([0, 0, 1, 1, 520231219195547654, 1920999348182335494, 0, 717764728666550278, 6609635343258038, 492664281263345670, 1389398516147625990, 1857456398358274054, 6477247313097802, 420833965247058014, 2227919936698105862, 0, 232731330251067398, 7269547656032918, 295121907042766854, 1174097186198863878, 1785953271163682822, 7559577670456690, 7287234238984934, 8901385314304574, 1466682445549862918, 0, 0, 7022853492118730, 6697793581773366, 806141974525027022, 864064900745687138, 21, 6556678186488946, 8916296131146902, 78649260365934598, 7313003832800954, 7066988450149594, 0, 563, 563, 662027697010827986, 21, 21, 346774601697969998, 8829271414932686, 0, 6609635032478826, 60679451988426758, 0, 3291292421489500166, 2669333083678262378, 2579556657894437774, 1750935025568547206] ++ tail) = some tail from by
      intro tail
      rfl) suffix4453
  | decide +kernel

theorem ok_root_10_11_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.l T4_11.l T5_8.l suffix4454 = some suffix4548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.l T4_11.l T5_8.l ([0, 1, 1478934526392782854, 1586739451121709062, 1, 2604807250701410310, 1281365755286474758, 1353256266456428550, 1, 1, 2479322513413873670, 1, 637104941524668422, 0, 971, 311707147031245046, 1, 1, 971, 971, 971, 1, 971, 971, 428563225919877198, 455479287756091510, 971, 971, 971, 971, 971, 5924132298314486, 203836260043682126, 239790290263552398, 971, 971, 971, 951244356230770694, 971, 971, 77678295855911406, 131642326547132958, 971, 971, 971, 971, 1271821994802040838, 1370602153859993606, 0, 971, 971, 971, 971, 563, 563, 971, 971, 563, 971, 971, 971, 971, 971, 971, 0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 1, 2469717180345384966] ++ tail) = some tail from by
      intro tail
      rfl) suffix4548
  | decide +kernel

theorem ok_root_10_11_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.l T4_11.l T5_8.r suffix4548 = some suffix4650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.l T4_11.l T5_8.r ([0, 1, 1, 1703525195433029638, 2766681673363677190, 1425120389338943494, 1515025298976452614, 1803079521834045446, 1874917256504578054, 0, 1, 1, 1, 1, 1, 1, 1, 2028056897171517446, 2018952970949988358, 1, 1, 1, 3451325247505301510, 1, 1, 4131394812215554110, 1, 2775873993816375302, 0, 347674371382251830, 1207808600122675206, 1180672713295532038, 1, 5, 971, 5, 1351633457225707526, 5853797905494798, 159, 266750315368214982, 159, 392886289440944262, 159, 924090877217599494, 159, 5800935473124278, 159, 176599157992002118, 159, 971, 159, 971, 159, 1014448630532141134, 1469338349641125894, 1568034971593601030, 0, 971, 2342802804221902854, 1, 1, 971, 1, 971, 971, 971, 971, 2342486196622462982, 971, 971, 971, 971, 971, 159, 971, 2090583916220076038, 971, 971, 971, 3261712414636646406, 971, 159, 971, 159, 971, 971, 971, 971, 0, 159, 159, 159, 3297635632811532294, 159, 159, 159, 159, 159, 159, 159, 2622540449053417478, 2793356126034198534] ++ tail) = some tail from by
      intro tail
      rfl) suffix4650
  | decide +kernel

theorem ok_root_10_11_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.l T4_11.r T5_8.l suffix4650 = some suffix4651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.l T4_11.r T5_8.l ([2308150637632405510] ++ tail) = some tail from by
      intro tail
      rfl) suffix4651
  | decide +kernel

theorem ok_root_10_11_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.l T4_11.r T5_8.r suffix4651 = some suffix4652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.l T4_11.r T5_8.r ([2676909254051192838] ++ tail) = some tail from by
      intro tail
      rfl) suffix4652
  | decide +kernel

theorem ok_root_10_11_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.r T4_11.l T5_8.l suffix4652 = some suffix4657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.r T4_11.l T5_8.l ([0, 1, 3443276521590816774, 3762855898488094726, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4657
  | decide +kernel

theorem ok_root_10_11_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.r T4_11.l T5_8.r suffix4657 = some suffix4667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.r T4_11.l T5_8.r ([0, 3636808314427318278, 3870880965410832390, 1, 1, 4122906065020862470, 4572992966714540038, 3645146994040717318, 3879052527989358598, 4609610732455379654] ++ tail) = some tail from by
      intro tail
      rfl) suffix4667
  | decide +kernel

theorem ok_root_10_11_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.r T4_11.r T5_8.l suffix4667 = some suffix4667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_5.l T3_10.r T4_11.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4667
  | decide +kernel

theorem ok_root_10_11_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.r T4_11.r T5_8.r suffix4667 = some suffix4668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_5.l T3_10.r T4_11.r T5_8.r ([3136698147555155974] ++ tail) = some tail from by
      intro tail
      rfl) suffix4668
  | decide +kernel

theorem ok_root_10_11_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.l T4_11.l T5_8.l suffix4668 = some suffix4790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.l T4_11.l T5_8.l ([0, 897548056876724230, 1077239043332018182, 2280451140538441734, 2541272736398778374, 6284291663057246, 0, 971, 971, 320432820004581646, 365354492863967534, 971, 971, 971, 971, 971, 5, 221309613360804294, 971, 971, 971, 971, 971, 971, 5585474479420062, 23485566754476702, 971, 971, 407, 971, 971, 971, 407, 5435897973510990, 407, 971, 407, 407, 663449240663142406, 807102676926779398, 0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 407, 407, 971, 971, 971, 971, 2100351599546998790, 2343150043737718790, 6134242769286202, 5619714461963330, 23529084147462454, 374290765452407246, 0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 1280993160175600754, 1685501241740857350, 2117411115921092918] ++ tail) = some tail from by
      intro tail
      rfl) suffix4790
  | decide +kernel

theorem ok_root_10_11_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.l T4_11.l T5_8.r suffix4790 = some suffix4869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.l T4_11.l T5_8.r ([0, 2829041128914882566, 0, 971, 971, 971, 5748073049150530, 86448000624194246, 5, 971, 159, 971, 159, 5, 5295237836550974, 971, 971, 971, 491129681198707070, 806741684602794758, 950628587067650054, 1252008959087128854, 0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 159, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 0, 159, 159, 159, 159, 159, 159, 971, 971, 2594845736062402566, 2891467456343347206, 275299027472348362, 770123584403083958, 0, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 971, 2747403425773942202, 2477267837034459758, 2756209332687193030] ++ tail) = some tail from by
      intro tail
      rfl) suffix4869
  | decide +kernel

theorem ok_root_10_11_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.l T4_11.r T5_8.l suffix4869 = some suffix4872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.l T4_11.r T5_8.l ([0, 2523149073610670086, 2405369259840446470] ++ tail) = some tail from by
      intro tail
      rfl) suffix4872
  | decide +kernel

theorem ok_root_10_11_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.l T4_11.r T5_8.r suffix4872 = some suffix4873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.l T4_11.r T5_8.r ([2612095235046879398] ++ tail) = some tail from by
      intro tail
      rfl) suffix4873
  | decide +kernel

theorem ok_root_10_11_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.r T4_11.l T5_8.l suffix4873 = some suffix4882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.r T4_11.l T5_8.l ([0, 3771871228879134758, 4122843758601167174, 3415691948615155718, 3780148983655997446, 3406850385118028790, 3771351323088037130, 3370417856878354934, 3635830905737462534] ++ tail) = some tail from by
      intro tail
      rfl) suffix4882
  | decide +kernel

theorem ok_root_10_11_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.r T4_11.l T5_8.r suffix4882 = some suffix4892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.r T4_11.l T5_8.r ([0, 4446759506186961494, 4590610587966202806, 4049986471717773454, 4220793189321277814, 4528369433320899946, 3870201773270353490, 3906081036464752474, 3842684003955991550, 4022511123543672026] ++ tail) = some tail from by
      intro tail
      rfl) suffix4892
  | decide +kernel

theorem ok_root_10_11_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.r T4_11.r T5_8.l suffix4892 = some suffix4893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_6.l T2_5.r T3_10.r T4_11.r T5_8.l ([3028567364458504198] ++ tail) = some tail from by
      intro tail
      rfl) suffix4893
  | decide +kernel

theorem ok_root_10_11_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.r T4_11.r T5_8.r suffix4893 = some suffix4894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_5.r.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_6.l T2_5.r T3_10.r T4_11.r T5_8.r ([3914733656264327174] ++ tail) = some tail from by
      intro tail
      rfl) suffix4894
  | decide +kernel

theorem ok_root_10_11_8_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.l.l suffix4895 = some suffix4896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.l.l ([268689852813930510] ++ tail) = some tail from by
      intro tail
      rfl) suffix4896
  | decide +kernel

theorem ok_root_10_11_8_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.l.r suffix4896 = some suffix4897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.l.r ([403657103945461886] ++ tail) = some tail from by
      intro tail
      rfl) suffix4897
  | decide +kernel

theorem ok_root_10_11_8_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.l.l suffix4897 = some suffix4898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.l.l ([1096771178924847110] ++ tail) = some tail from by
      intro tail
      rfl) suffix4898
  | decide +kernel

theorem ok_root_10_11_8_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.l.r suffix4898 = some suffix4899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.l.r ([1141622525897584646] ++ tail) = some tail from by
      intro tail
      rfl) suffix4899
  | decide +kernel

theorem ok_root_10_11_8_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.l.l suffix4899 = some suffix4900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.l.l ([1984709831288152070] ++ tail) = some tail from by
      intro tail
      rfl) suffix4900
  | decide +kernel

theorem ok_root_10_11_8_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.l.r suffix4900 = some suffix4930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.l.r ([0, 1, 1, 83, 1, 1, 563, 2791121770548764678, 563, 83, 563, 971, 563, 1, 563, 539473177226891974, 563, 83, 563, 3746993078315245982, 563, 83, 563, 563, 563, 83, 563, 563, 563, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix4930
  | decide +kernel

theorem ok_root_10_11_8_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.l.l suffix4930 = some suffix4931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4931
  | decide +kernel

theorem ok_root_10_11_8_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.l.r suffix4931 = some suffix4942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.l.r ([0, 83, 83, 83, 83, 83, 83, 83, 563, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix4942
  | decide +kernel

theorem ok_root_10_11_8_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.l.l suffix4942 = some suffix4975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.l.l ([0, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 6170199438668774, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix4975
  | decide +kernel

theorem ok_root_10_11_8_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.l.r suffix4975 = some suffix5008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.l.r ([0, 6469188914394370, 6416446690850074, 6117560311190342, 6047225909990246, 563, 971, 563, 276052183621751078, 971, 6363610053457290, 6091077542777846, 6011964236813310, 563, 971, 407, 971, 563, 6794480702691010, 563, 6486780999791946, 563, 563, 563, 83, 563, 6732865177327354, 407, 6442749028578730, 407, 563, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix5008
  | decide +kernel

theorem ok_root_10_11_8_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.l.l suffix5008 = some suffix5009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.l.l ([402997251963203590] ++ tail) = some tail from by
      intro tail
      rfl) suffix5009
  | decide +kernel

theorem ok_root_10_11_8_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.l.r suffix5009 = some suffix5042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.l.r ([0, 140882622132761006, 176841050399142374, 1, 437763956090581174, 753240032944058374, 83, 1, 83, 32752250593989182, 86716281285218918, 302708743794053398, 356655182316024134, 455822318078201862, 482720787736784934, 1005173194048032774, 1014039698806083590, 6196673516508038, 83, 104932981260415454, 83, 563, 83, 609151353305772038, 83, 6179012602524698, 911, 5818605069398630, 50766649002807942, 407, 407, 563, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5042
  | decide +kernel

theorem ok_root_10_11_8_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.l.l suffix5042 = some suffix5073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.l.l ([0, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix5073
  | decide +kernel

theorem ok_root_10_11_8_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.l.r suffix5073 = some suffix5106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.l.r ([0, 563, 971, 563, 971, 563, 971, 563, 971, 563, 971, 563, 971, 563, 971, 563, 563, 563, 563, 563, 83, 563, 563, 563, 563, 563, 563, 407, 407, 563, 563, 563, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix5106
  | decide +kernel

theorem ok_root_10_11_8_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.l.l suffix5106 = some suffix5122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.l.l ([0, 563, 563, 563, 1, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix5122
  | decide +kernel

theorem ok_root_10_11_8_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.l.r suffix5122 = some suffix5152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.l.r ([0, 563, 83, 83, 563, 971, 563, 971, 1, 2027480843721674758, 563, 971, 1, 1, 563, 83, 563, 83, 563, 83, 563, 83, 407, 83, 563, 83, 563, 563, 563, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5152
  | decide +kernel

theorem ok_root_10_11_8_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.l.l suffix5152 = some suffix5153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.l.l ([7969076390810582] ++ tail) = some tail from by
      intro tail
      rfl) suffix5153
  | decide +kernel

theorem ok_root_10_11_8_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.l.r suffix5153 = some suffix5154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.l.r ([7995575936529458] ++ tail) = some tail from by
      intro tail
      rfl) suffix5154
  | decide +kernel

theorem ok_root_10_11_8_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.l.l suffix5154 = some suffix5155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.l.l ([295711450519261406] ++ tail) = some tail from by
      intro tail
      rfl) suffix5155
  | decide +kernel

theorem ok_root_10_11_8_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.l.r suffix5155 = some suffix5156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.l.r ([412664303149691230] ++ tail) = some tail from by
      intro tail
      rfl) suffix5156
  | decide +kernel

theorem ok_root_10_11_8_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.l.l suffix5156 = some suffix5157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.l.l ([1265511165138952534] ++ tail) = some tail from by
      intro tail
      rfl) suffix5157
  | decide +kernel

theorem ok_root_10_11_8_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.l.r suffix5157 = some suffix5183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.l.r ([0, 563, 899980070119704698, 563, 83, 2688567742534322490, 83, 563, 563, 563, 83, 563, 563, 563, 83, 1152163597504596610, 83, 563, 563, 563, 563, 83, 563, 563, 563, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5183
  | decide +kernel

theorem ok_root_10_11_8_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.l.l suffix5183 = some suffix5184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.l.l ([1930772506585874438] ++ tail) = some tail from by
      intro tail
      rfl) suffix5184
  | decide +kernel

theorem ok_root_10_11_8_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.l.r suffix5184 = some suffix5202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.l.r ([0, 83, 83, 83, 83, 83, 83, 563, 83, 83, 83, 563, 83, 83, 83, 563, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5202
  | decide +kernel

theorem ok_root_10_11_8_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.l.l suffix5202 = some suffix5231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.l.l ([0, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix5231
  | decide +kernel

theorem ok_root_10_11_8_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.l.r suffix5231 = some suffix5264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.l.r ([0, 563, 911, 563, 911, 563, 563, 563, 83, 563, 911, 563, 911, 563, 563, 407, 407, 563, 911, 563, 911, 563, 563, 563, 563, 563, 911, 563, 563, 563, 563, 563, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix5264
  | decide +kernel

theorem ok_root_10_11_8_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.l.l suffix5264 = some suffix5265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.l.l ([7208189509980902] ++ tail) = some tail from by
      intro tail
      rfl) suffix5265
  | decide +kernel

theorem ok_root_10_11_8_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.l.r suffix5265 = some suffix5298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.l.r ([0, 563, 83, 911, 83, 563, 83, 563, 83, 563, 911, 911, 911, 407, 83, 563, 83, 563, 911, 911, 83, 563, 83, 563, 83, 563, 911, 911, 911, 563, 563, 563, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5298
  | decide +kernel

theorem ok_root_10_11_8_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.l.l suffix5298 = some suffix5319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.l.l ([0, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix5319
  | decide +kernel

theorem ok_root_10_11_8_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.l.r suffix5319 = some suffix5352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.l.r ([0, 563, 563, 563, 83, 563, 563, 563, 83, 563, 563, 407, 407, 563, 563, 563, 563, 563, 563, 563, 83, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix5352
  | decide +kernel

theorem ok_root_10_11_8_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.l.l suffix5352 = some suffix5371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.l.l ([0, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix5371
  | decide +kernel

theorem ok_root_10_11_8_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.l.r suffix5371 = some suffix5404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_6.r.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.l.r ([0, 563, 83, 83, 83, 563, 83, 563, 83, 407, 83, 563, 83, 563, 83, 563, 83, 563, 83, 563, 83, 563, 83, 563, 83, 563, 83, 563, 83, 563, 83, 563, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5404
  | decide +kernel

theorem ok_root_10_11_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_6.r T2_5.l T3_10.l T4_11.l T5_8.l suffix4894 = some suffix5404 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_5.l T3_10.l T4_11.l T5_8.l suffix4895 = some suffix5404
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5152)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4942)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4899)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4897)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4896)
            · exact ok_root_10_11_8_b16_b0
            · exact ok_root_10_11_8_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4898)
            · exact ok_root_10_11_8_b16_b2
            · exact ok_root_10_11_8_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4900)
            · exact ok_root_10_11_8_b16_b4
            · exact ok_root_10_11_8_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4931)
            · exact ok_root_10_11_8_b16_b6
            · exact ok_root_10_11_8_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4975)
            · exact ok_root_10_11_8_b16_b8
            · exact ok_root_10_11_8_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5009)
            · exact ok_root_10_11_8_b16_b10
            · exact ok_root_10_11_8_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5073)
            · exact ok_root_10_11_8_b16_b12
            · exact ok_root_10_11_8_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5122)
            · exact ok_root_10_11_8_b16_b14
            · exact ok_root_10_11_8_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5202)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5156)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5153)
            · exact ok_root_10_11_8_b16_b16
            · exact ok_root_10_11_8_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5155)
            · exact ok_root_10_11_8_b16_b18
            · exact ok_root_10_11_8_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5157)
            · exact ok_root_10_11_8_b16_b20
            · exact ok_root_10_11_8_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5184)
            · exact ok_root_10_11_8_b16_b22
            · exact ok_root_10_11_8_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5298)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5231)
            · exact ok_root_10_11_8_b16_b24
            · exact ok_root_10_11_8_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
            · exact ok_root_10_11_8_b16_b26
            · exact ok_root_10_11_8_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5319)
            · exact ok_root_10_11_8_b16_b28
            · exact ok_root_10_11_8_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5371)
            · exact ok_root_10_11_8_b16_b30
            · exact ok_root_10_11_8_b16_b31

theorem ok_root_10_11_8_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.l suffix5405 = some suffix5438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.l ([0, 6522154266661978, 6513375303169170, 83, 83, 83, 240709480927269558, 83, 83, 6442929375360202, 159, 83, 83, 96471147733693150, 159, 83, 83, 83, 6952930346833562, 83, 83, 83, 83, 83, 83, 6856121947535010, 159, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5438
  | decide +kernel

theorem ok_root_10_11_8_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.r suffix5438 = some suffix5439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.r ([700613203876295046] ++ tail) = some tail from by
      intro tail
      rfl) suffix5439
  | decide +kernel

theorem ok_root_10_11_8_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.l suffix5439 = some suffix5440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.l ([1181935106033979398] ++ tail) = some tail from by
      intro tail
      rfl) suffix5440
  | decide +kernel

theorem ok_root_10_11_8_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.r suffix5440 = some suffix5441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.r ([1244739321772822534] ++ tail) = some tail from by
      intro tail
      rfl) suffix5441
  | decide +kernel

theorem ok_root_10_11_8_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.l suffix5441 = some suffix5474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.l ([0, 1506405153508691974, 1434303690532343814, 83, 83, 1, 3636870187382251526, 83, 83, 3146527749841301510, 159, 83, 83, 3565744673033760774, 3970707784566259718, 83, 83, 83, 83, 83, 83, 3756000182770475646, 3756000087962575734, 83, 83, 83, 83, 83, 83, 3566519012037079046, 4084050106694696966, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5474
  | decide +kernel

theorem ok_root_10_11_8_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.r suffix5474 = some suffix5503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.r ([0, 1353230212623020038, 83, 3753972513523220486, 1, 159, 159, 83, 159, 159, 159, 83, 159, 755474074380359026, 159, 83, 83, 3674794436738073810, 3521425629953951298, 83, 3727179957137539078, 159, 159, 83, 83, 159, 159, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5503
  | decide +kernel

theorem ok_root_10_11_8_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.l suffix5503 = some suffix5529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5529
  | decide +kernel

theorem ok_root_10_11_8_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.r suffix5529 = some suffix5552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.r ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5552
  | decide +kernel

theorem ok_root_10_11_8_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.l suffix5552 = some suffix5585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.l ([0, 159, 159, 5985687610200966, 159, 159, 159, 83, 83, 159, 159, 5932842349310986, 159, 159, 159, 971, 159, 159, 159, 83, 83, 159, 159, 83, 83, 159, 159, 6390006821811642, 159, 159, 159, 159, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5585
  | decide +kernel

theorem ok_root_10_11_8_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.r suffix5585 = some suffix5613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.r ([0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 159, 83, 159, 159, 159, 159, 159, 159, 159, 159, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix5613
  | decide +kernel

theorem ok_root_10_11_8_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.l suffix5613 = some suffix5646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 131677510776599182, 159, 401603217676267886, 446551253036503446, 518635235554857054, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 6029564912145466, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5646
  | decide +kernel

theorem ok_root_10_11_8_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.r suffix5646 = some suffix5670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_6.r.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.r ([0, 159, 83, 159, 83, 159, 159, 159, 83, 83, 159, 83, 83, 83, 83, 83, 159, 159, 83, 159, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5670
  | decide +kernel

theorem ok_root_10_11_8_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.l suffix5670 = some suffix5703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_6.r.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.l ([0, 971, 159, 83, 83, 971, 159, 971, 83, 971, 159, 971, 159, 971, 159, 971, 159, 971, 159, 83, 83, 971, 159, 83, 83, 159, 159, 83, 83, 971, 159, 563, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix5703
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_05
