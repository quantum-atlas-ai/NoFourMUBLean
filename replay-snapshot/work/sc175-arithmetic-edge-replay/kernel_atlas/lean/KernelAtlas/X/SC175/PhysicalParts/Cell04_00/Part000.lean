import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell04_00
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_0.v).add v.v) T1_4 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7216003659283066, 7188258406730162, 7294086391966322, 0, 0, 0, 0, 0, 800032485853306878, 4608582255199274234, 4077384947560057338, 2983502818953710606, 2011156308099837910, 1115706586703110142, 7786967011372310, 4608200028921263690, 4608466793769130666, 3325758798732414022, 2416752953802440638] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix19 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([7073995213974106, 0, 0, 754776331162700498, 1507238641322359050, 7620310913226806, 377638950867393354, 0, 0, 997794355389286770, 0, 0, 403740678249089570, 607890141856605710, 1570190608342558106, 0, 21, 6406334017991698, 21, 6907221077268210, 7030066038224338, 0, 0, 1364588912458380190, 8487950061077534, 0, 0, 243192506102863690, 21, 7321911578154634, 0, 0, 1750935025568547206, 0, 60679451988426758, 6609635032478826, 1466682445549862918, 0, 2579556657894437774, 2669333083678262378, 3291292421489500166, 2227919936698105862, 0, 0, 8829271414932686, 78649260365934598, 662027697010827986, 864064900745687138, 21, 6556678186488946, 7066988450149594, 6697793581773366, 346774601697969998, 8916296131146902, 0, 391, 391, 806141974525027022, 21, 21, 7313003832800954, 7022853492118730, 0, 1857456398358274054, 492664281263345670, 420833965247058014, 1389398516147625990, 6477247313097802, 6609635343258038, 717764728666550278, 0, 1785953271163682822, 7287234238984934, 295121907042766854, 8901385314304574, 1174097186198863878, 7559577670456690, 7269547656032918, 232731330251067398, 0, 1920999348182335494, 520231219195547654, 1, 1, 0, 0, 1831833742908973062, 1, 115230505256038398, 4607637662984069494, 4228885443764193314, 0, 0, 1686651411549282302, 1334816873511014398, 0, 4219879777539916922, 3715475940611033162, 3472280388680821762, 0, 2226353940054794238] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix120 = some suffix149 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 21, 0, 21, 21, 21, 0, 7075424017139426, 21, 7603300605146666, 0, 6917266317931738, 7163225991878234, 7004973920842802, 7541857105318814, 295631607832408070, 21, 7189781506397706, 0, 0, 0, 467388714993602566, 1453126685471928326, 0, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix149
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix149 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([1720383456196866006, 2180648214284877230, 0, 1049347078608608886, 0, 1189442787070713670, 31533279753965502, 0, 5549775500795350, 1306051497348861254, 887216620460330430, 472885931382951382, 328770966770798262, 4872012449246590, 4959982011125206, 941260310026874254, 0, 32971887621447334, 6019911068675334, 932252556763663894, 202820011575328766, 1023684159404514982, 5144674261552726, 5584302977646502, 1874270847267511582, 923246169457893078, 1685537047965605206, 0, 0, 5566504223542430, 193662651817774550, 0, 5685079756016902, 6045195768204790, 130612240105885438, 545523445661081598, 0, 8256863456386390, 791559747554777930, 7040883905145698, 6679866143500858, 6486128792840546, 6943332657417050, 610747920434583906, 0, 0, 2206771786474015618] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix196 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([2037197130154622590, 2577901764163611474, 0, 0, 1087324638419344790, 1858328029944618022, 1772403909755674418, 0, 5686054239284382, 6054944744541018, 5163151277698018, 0, 6882400248863854, 773101043645946866, 6785029021150002, 7374410177362946, 6152487502331286, 493517621719735822, 0, 21, 5895962566413622, 21, 21, 21, 5004727674822486, 21, 175648554181873222, 220684593580728310, 5214635126975758, 5240868904381974, 6284368852847066, 6653933457214186, 21, 6652795451320946, 0, 6124454826307102, 21, 21, 779746329994756094, 5337402739920774, 411096449255677950, 7366622847458446, 6995679769463634, 7611182749265046, 7410302020242146, 215680197461425246, 8413198320993986, 306243646327437862, 5, 1830277299094690650, 2335410008700754538, 0, 1774426705063271558, 2144258143847193670, 833173945058405678, 1040339528034311742, 2091477779538254058, 176849847257008466, 528464869596019250, 2306194216469928998, 2415481745978693722, 0, 5, 1468533138685697710, 5, 2488260172447750418, 5, 1159513908612963042, 1993242024664373882, 5, 2749204973781784730, 5, 2435289901927766282, 0, 0, 1238252399904052378, 1986086856810771938, 0, 179429974942424726, 8847711357705278, 2362941208696724058, 2264561640676530514, 2697485656073968338, 0, 21, 5844049338665490, 0, 21, 0, 21, 21, 21, 0, 5851346790239678, 21, 21, 21, 0, 21, 0, 4713438548725110, 4616552902586070, 21, 6327580904966658, 21, 1369102206250917214, 310755791635762718, 1032621737487472850, 0, 293031346426695638, 888007462048366590, 5486309256875582, 5608844975542270, 8310898247137474, 7373886535163166, 21, 8824177210157510, 1774593186853821990, 5, 680235352674332414, 1225548675729047478, 656425281891866142, 1201527171722516642, 6494784505367010, 322634691628768218, 0, 0, 0, 8566404246955370, 729581715166324306, 21, 1913484481231762054, 2643506987119154118, 1391610800562054086, 135105746254336850, 0, 8010520545742054, 8222227419818690, 0, 1165585665056840958, 5, 2039028674384108234, 1044742762271066906, 0, 2211265391409366354, 2589567210536171858, 927738798917539498, 17, 990788463488776926, 945753819588033218, 1044262244344404642, 0, 0, 8678920553392466, 0, 17, 8821177462187530, 378301669904565802, 351280372937693650, 791525223421369026, 826291781025786522, 932992787797412514, 0, 63049893574550534, 0, 756604278782215402, 945377685642287850, 402900639209868374, 5172065504980190, 1666340242936073646, 2486039767333391042] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix367 = some suffix391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([2289890860732328714, 2065995409591188510, 0, 1400618406982363150, 1080808782767856662, 0, 0, 17, 1679778290363014138, 8828059241162978, 0, 0, 17, 0, 1642766927062714730, 2308168996003858826, 13, 2288585071527937394, 0, 720575576202977766, 0, 1634084925552003162, 2137375060223019554, 567453137291207006] ++ tail) = some tail from by
      intro tail
      rfl) suffix391
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix391 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2911475449981347354, 2803415997731487758, 2686286476910125062, 2110845796510834694, 2299566058453204998] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix396 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2785875635655450630, 2893557303865696262, 2416721028209532934, 0, 0, 0, 0, 2740136029710925830, 1957169255446192134, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_0.v).add T3_8.v).add v.v) T1_4 T2_0 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix407 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix407 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix407 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix407 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix407 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix407 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix407 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 1, 0, 1, 1, 1, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_0.v).add T3_8.v).add T4_7.v).add v.v) T1_4 T2_0 T3_8 T4_7 v

theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_8_7_4 : run_root_8_7 T5_4 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_8_7_5 : run_root_8_7 T5_5 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix415 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix415 = some suffix419 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_7 ([0, 3379233734848266246, 3545928266363813894, 4301640530831474694] ++ tail) = some tail from by
      intro tail
      rfl) suffix419
  | decide +kernel

theorem ok_root_8_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_8.l T4_7.l T5_8.l suffix420 = some suffix421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_8.l T4_7.l T5_8.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix421
  | decide +kernel

theorem ok_root_8_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_8.l T4_7.l T5_8.r suffix421 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_8.l T4_7.l T5_8.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_8_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_8.l T4_7.r T5_8.l suffix422 = some suffix422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_8.l T4_7.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix422
  | decide +kernel

theorem ok_root_8_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_8.l T4_7.r T5_8.r suffix422 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_8.l T4_7.r T5_8.r ([3397801320674926598] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_8_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_8.r T4_7.l T5_8.l suffix423 = some suffix424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.l T3_8.r T4_7.l T5_8.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix424
  | decide +kernel

theorem ok_root_8_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_8.r T4_7.l T5_8.r suffix424 = some suffix425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.l T3_8.r T4_7.l T5_8.r ([3362167558289104902] ++ tail) = some tail from by
      intro tail
      rfl) suffix425
  | decide +kernel

theorem ok_root_8_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_8.r T4_7.r T5_8.l suffix425 = some suffix426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.l T3_8.r T4_7.r T5_8.l ([3834061206846021638] ++ tail) = some tail from by
      intro tail
      rfl) suffix426
  | decide +kernel

theorem ok_root_8_7_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_8.r T4_7.r T5_8.r suffix426 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.l T3_8.r T4_7.r T5_8.r ([0, 1, 3654716781361029126, 4095217079390502918, 3798515739157164038, 3960548225809342470, 3789833265920933894, 4221291197595648006, 3960609815388889094] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_8_7_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_8.l T4_7.l T5_8.l suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_8.l T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_8_7_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_8.l T4_7.l T5_8.r suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_8.l T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_8_7_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_8.l T4_7.r T5_8.l suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_8.l T4_7.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_8_7_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_8.l T4_7.r T5_8.r suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_8.l T4_7.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_8_7_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_8.r T4_7.l T5_8.l suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.l T2_0.r T3_8.r T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_8_7_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_8.r T4_7.l T5_8.r suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.l T2_0.r T3_8.r T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_8_7_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_8.r T4_7.r T5_8.l suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.l T2_0.r T3_8.r T4_7.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_8_7_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_8.r T4_7.r T5_8.r suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_0.r.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.l T2_0.r T3_8.r T4_7.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_8_7_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_8.l T4_7.l T5_8.l suffix435 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_8.l T4_7.l T5_8.l ([0, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_8_7_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_8.l T4_7.l T5_8.r suffix442 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_8.l T4_7.l T5_8.r ([0, 1, 1, 1, 1, 1, 1, 1876179434959990790, 1841151944622477318] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_8_7_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_8.l T4_7.r T5_8.l suffix451 = some suffix455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_8.l T4_7.r T5_8.l ([0, 1, 4157349840528035846, 4129880019435721334] ++ tail) = some tail from by
      intro tail
      rfl) suffix455
  | decide +kernel

theorem ok_root_8_7_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_8.l T4_7.r T5_8.r suffix455 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_8.l T4_7.r T5_8.r ([0, 3663223564673396742, 3155055283306704902, 3941875703409553414, 3172745058453549094, 2280945251310596926, 1106560687024043474, 3199265901878398982, 1669554273379152486, 3063700988012098382, 1686970962403726834, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_8_7_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_8.r T4_7.l T5_8.l suffix468 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.l T3_8.r T4_7.l T5_8.l ([0, 1, 1, 1, 1, 1, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 1, 1, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_8_7_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_8.r T4_7.l T5_8.r suffix511 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.l T3_8.r T4_7.l T5_8.r ([0, 1, 1, 1, 1, 1, 1, 3574099794788687878, 1, 1, 1, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 0, 223, 1, 223, 1, 223, 1, 223, 223, 1, 223, 1, 223, 855, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 1, 223, 223, 1, 1, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 0, 223, 1, 223, 3336089861427949574, 1, 1, 223, 1179, 223, 1, 223, 1179, 223, 2408770499064398726, 223, 223, 223, 2606691388345549842, 223, 223, 223, 1, 223, 223, 223, 1, 223, 223, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_8_7_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_8.r T4_7.r T5_8.l suffix634 = some suffix650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.l T3_8.r T4_7.r T5_8.l ([0, 4230004199996006406, 4607620988483248182, 4383126261319909382, 4607708554796220606, 1, 4607199141274526030, 4490571563404058630, 4463075388480455222, 4607365807991792094, 4607778906611925150, 4427046063985189798, 4607269179515683438, 1, 1, 4454876850080882694] ++ tail) = some tail from by
      intro tail
      rfl) suffix650
  | decide +kernel

theorem ok_root_8_7_8_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.l suffix651 = some suffix652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.l ([3879343158448775174] ++ tail) = some tail from by
      intro tail
      rfl) suffix652
  | decide +kernel

theorem ok_root_8_7_8_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.r suffix652 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.r ([3483703217923141638] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_8_7_8_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.l suffix653 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.l ([4212003184084848646] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_8_7_8_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.r suffix654 = some suffix655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.r ([3645402430926368774] ++ tail) = some tail from by
      intro tail
      rfl) suffix655
  | decide +kernel

theorem ok_root_8_7_8_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.l suffix655 = some suffix656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.l ([4068493956695646214] ++ tail) = some tail from by
      intro tail
      rfl) suffix656
  | decide +kernel

theorem ok_root_8_7_8_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.r suffix656 = some suffix657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.r ([3735877962594893830] ++ tail) = some tail from by
      intro tail
      rfl) suffix657
  | decide +kernel

theorem ok_root_8_7_8_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.l suffix657 = some suffix658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.l ([4428135946322165766] ++ tail) = some tail from by
      intro tail
      rfl) suffix658
  | decide +kernel

theorem ok_root_8_7_8_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.r suffix658 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.r ([0, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 4023449532916412422, 511, 4005672105477545990, 511, 4131491737685123078, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511, 511] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_8_7_8_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.l suffix691 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_8_7_8_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.r suffix692 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_8_7_8_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.l suffix693 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_8_7_8_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.r suffix693 = some suffix694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.r ([3407125101122392070] ++ tail) = some tail from by
      intro tail
      rfl) suffix694
  | decide +kernel

theorem ok_root_8_7_8_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.l suffix694 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_8_7_8_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.r suffix695 = some suffix696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix696
  | decide +kernel

theorem ok_root_8_7_8_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.l suffix696 = some suffix697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.l ([3978404860900892678] ++ tail) = some tail from by
      intro tail
      rfl) suffix697
  | decide +kernel

theorem ok_root_8_7_8_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.r suffix697 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.l T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.r ([3663715458922713094] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_8_7_8_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.l suffix698 = some suffix731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix731
  | decide +kernel

theorem ok_root_8_7_8_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.r suffix731 = some suffix764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.r ([0, 223, 223, 223, 511, 223, 223, 223, 223, 223, 1, 223, 2606275637433856222, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix764
  | decide +kernel

theorem ok_root_8_7_8_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.l suffix764 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.l ([0, 223, 223, 223, 4454315027981045846, 223, 223, 223, 223, 223, 223, 3887714249278959806, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_8_7_8_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.r suffix795 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.r ([0, 223, 511, 511, 511, 223, 511, 511, 511, 223, 2515913931692700150, 3127401563534856710, 2416527365866713942, 223, 511, 3726133779001978886, 511, 223, 223, 223, 511, 223, 223, 223, 511, 223, 223, 223, 1678086680817981066, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_8_7_8_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.l suffix828 = some suffix861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix861
  | decide +kernel

theorem ok_root_8_7_8_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.r suffix861 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.r ([0, 223, 223, 223, 223, 223, 511, 223, 511, 223, 223, 223, 223, 223, 1179, 223, 511, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_8_7_8_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.l suffix894 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 4607488686796587654, 4607761176676712886, 223, 223, 223, 223, 223, 223, 4607761339608908070, 1179, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_8_7_8_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.r suffix927 = some suffix960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.r ([0, 223, 511, 511, 511, 223, 511, 511, 511, 223, 511, 511, 511, 223, 511, 511, 511, 223, 223, 223, 223, 223, 223, 223, 511, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix960
  | decide +kernel

theorem ok_root_8_7_8_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.l suffix960 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.l ([3271911859882938374] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_8_7_8_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.r suffix961 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.r ([2534297414638800902] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_8_7_8_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.l suffix962 = some suffix963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.l ([3582089298938933254] ++ tail) = some tail from by
      intro tail
      rfl) suffix963
  | decide +kernel

theorem ok_root_8_7_8_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.r suffix963 = some suffix964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.r ([2479841626369814926] ++ tail) = some tail from by
      intro tail
      rfl) suffix964
  | decide +kernel

theorem ok_root_8_7_8_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.l suffix964 = some suffix965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.l ([3573590861724770310] ++ tail) = some tail from by
      intro tail
      rfl) suffix965
  | decide +kernel

theorem ok_root_8_7_8_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.r suffix965 = some suffix966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.r ([3065510335255695366] ++ tail) = some tail from by
      intro tail
      rfl) suffix966
  | decide +kernel

theorem ok_root_8_7_8_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.l suffix966 = some suffix967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.l ([3951260555434676230] ++ tail) = some tail from by
      intro tail
      rfl) suffix967
  | decide +kernel

theorem ok_root_8_7_8_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.r suffix967 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_4.r.r T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.r ([0, 223, 3218386740598968326, 3726414679111225350, 3272175372874936326, 223, 1179, 1179, 511, 1, 1, 3182244152066592774, 1179, 1179, 3708593425691856902, 3407300610800283654, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 2497943599430234614, 223, 223, 223, 1179] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_8_7_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.l T3_8.r T4_7.r T5_8.r suffix650 = some suffix999 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_0.l T3_8.r T4_7.r T5_8.r suffix651 = some suffix999
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix698)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix653)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix652)
            · exact ok_root_8_7_8_b23_b0
            · exact ok_root_8_7_8_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
            · exact ok_root_8_7_8_b23_b2
            · exact ok_root_8_7_8_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
            · exact ok_root_8_7_8_b23_b4
            · exact ok_root_8_7_8_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix658)
            · exact ok_root_8_7_8_b23_b6
            · exact ok_root_8_7_8_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix694)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
            · exact ok_root_8_7_8_b23_b8
            · exact ok_root_8_7_8_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
            · exact ok_root_8_7_8_b23_b10
            · exact ok_root_8_7_8_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
            · exact ok_root_8_7_8_b23_b12
            · exact ok_root_8_7_8_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix697)
            · exact ok_root_8_7_8_b23_b14
            · exact ok_root_8_7_8_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix960)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix828)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix731)
            · exact ok_root_8_7_8_b23_b16
            · exact ok_root_8_7_8_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix795)
            · exact ok_root_8_7_8_b23_b18
            · exact ok_root_8_7_8_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix861)
            · exact ok_root_8_7_8_b23_b20
            · exact ok_root_8_7_8_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
            · exact ok_root_8_7_8_b23_b22
            · exact ok_root_8_7_8_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
            · exact ok_root_8_7_8_b23_b24
            · exact ok_root_8_7_8_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix963)
            · exact ok_root_8_7_8_b23_b26
            · exact ok_root_8_7_8_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix965)
            · exact ok_root_8_7_8_b23_b28
            · exact ok_root_8_7_8_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix967)
            · exact ok_root_8_7_8_b23_b30
            · exact ok_root_8_7_8_b23_b31

theorem ok_root_8_7_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_8.l T4_7.l T5_8.l suffix999 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_8.l T4_7.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_8_7_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_8.l T4_7.l T5_8.r suffix999 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_4.r T2_0.r T3_8.l T4_7.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_8_7_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_8.l T4_7.r T5_8.l suffix999 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_4.r T2_0.r T3_8.l T4_7.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_8_7_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_8.l T4_7.r T5_8.r suffix999 = some suffix999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_4.r T2_0.r T3_8.l T4_7.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix999
  | decide +kernel

theorem ok_root_8_7_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_8.r T4_7.l T5_8.l suffix999 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_0.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_4.r T2_0.r T3_8.r T4_7.l T5_8.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_00
