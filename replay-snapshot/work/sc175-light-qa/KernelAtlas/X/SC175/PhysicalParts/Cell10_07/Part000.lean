import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell10_07
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_7.v).add v.v) T1_10 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2633057676277197846, 2479891308305599590, 3074014616026344162, 3762678331511892418, 13, 3871020565707888786, 5, 21, 4303462130374359090, 9, 3235794357118310210, 9, 9, 521143085357107234, 9, 1097148687089669562, 2010975026810984002, 836306935134078954, 7153692367145162, 7374501214828586, 1025241085288388642, 1867229205096306890, 7832619064498546, 1237121261662902674] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix24 = some suffix189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([3763214893999200170, 3155256865324013618, 3519784200818234206, 3353177995589276858, 3135321852208275462, 1579402097715757414, 2191285558348947462, 2613665926512549894, 7724906609583386, 0, 9, 233420507482207722, 2219080542275747846, 1390941286408831486, 9, 9, 7822831627761234, 2002565004550201350, 881779905675092438, 9, 1183173231307203850, 0, 1903266850800669818, 1106622211856275106, 1759142943223977834, 2524868624323055622, 1733022099956052326, 2254741230237782638, 2065676843192686042, 2515219412844287834, 1479691395395736350, 34783823325566458, 1164457407905011450, 2371333043799793670, 2766902946067210246, 1210275325348327550, 1893908778404204766, 989027137153407018, 9, 0, 9, 9, 9, 9, 2262578574915540554, 0, 2523656261351371758, 2739252487419598802, 0, 0, 116976582514705586, 8169581132383714, 21, 0, 8311345166424186, 1097641494728153242, 432343627193512994, 0, 2084389663589823754, 1143911019488630594, 5, 926310984644041146, 8310842089298778, 1453948302021219326, 2191172003061306682, 315249658144896962, 809899048558401538, 2011299370082768986, 5, 1043821255964236346, 5, 8776365345122242, 333264829588567946, 1201526579826530242, 1984339851205417082, 1345400346985372010, 7743996651583642, 7762473591511330, 0, 8012066850658746, 324256264737318154, 135106094058185726, 8635695742314586, 313961881037445978, 459143974013097794, 737769987246413762, 8494718494079546, 8241198441325882, 21, 21, 7976840178907138, 21, 0, 160497909769583242, 13, 7832008257403722, 88457907230137390, 620388439795733414, 1956413813931570722, 8363935721138322, 493905018887215330, 1114749947279842122, 7620911335218470, 1524638850306021522, 2190090486906100034, 8029582158470026, 1096674362339105634, 13, 1078845204688741922, 13, 7779806252788034, 934633258952157498, 493043002583890990, 1015346210267388130, 2009788506297923898, 7489347117857634, 961241441098357594, 8038068281641082, 0, 8337048899144202, 8144251843398274, 8275621974903506, 8152262846176170, 7770513174985982, 8046975623670862, 7924246003157618, 7647958889581314, 21, 7322486992637134, 7708802096376894, 143128483760215946, 0, 2001676864938056202, 2415269772628335218, 1142140178098297770, 5, 1605079339827731074, 2216632791964064514, 322389168997014782, 1262630515517693134, 2019374750068906706, 1200273823069379662, 1812042569182354494, 7932412630837610, 7933284604451450, 0, 2056609199701366354, 1372866550784071610, 1088124886154484034, 0, 1551274564817791178, 1784846019691813730, 13, 13, 422432365202446506, 1507197342800050314, 2127506018647677242, 1380700034143623746, 2119835124781554058, 0, 99077201798666546, 8240506674514362, 0, 720574268043360474, 8654459665127906] ++ tail) = some tail from by
      intro tail
      rfl) suffix189
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_7.v).add T3_2.v).add v.v) T1_10 T2_7 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix189 = some suffix189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix189
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix189 = some suffix189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix189
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix189 = some suffix189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix189
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix189 = some suffix189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix189
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix189 = some suffix189 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix189
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix189 = some suffix191 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([2641671375934390278, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix191
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix191 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([1751069178874085686, 0, 1, 2363542162095751174, 2786686742062088198, 2363620781882696174, 2859069018909007878, 1, 2102061177212346374, 1, 9, 2002999105619206606, 2624548170849656838, 0, 1, 2534415657615523846, 2759178537353584646, 2795549273731948550, 1, 2687471662576738774, 3172885198467764886, 2984827430677618694, 3236418467273646086, 1, 0, 1, 1, 9, 1, 2552534463130943822, 2984251866916307078, 1, 1, 1, 2327310922153992198, 2785777570826485766, 1, 1, 0, 1, 1, 3609074775538843654, 4309953493126934686, 1, 1, 3396975455576326150, 3652639198597816966, 1, 1, 1, 2947564307587096582, 0, 9, 9, 9, 3389460878580187366, 9, 9, 9, 2821489416899478358, 2912571590050930798, 3335163072919543814, 9, 9, 9, 9, 0, 3433143895729804490, 3877704033154110994, 3906390579547037878, 9, 9, 3545079393527804766, 3607391658553595362, 3869940239684001798, 4282931233460502886, 9, 3860620607721796398, 2822254246892847110, 3127725772670763014, 0, 3001160417408507910, 3553489639077933998] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_2.v).add T4_7.v).add v.v) T1_10 T2_7 T3_2 T4_7 v

theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix274 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_7_2 : run_root_2_7 T5_2 suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_7_3 : run_root_2_7 T5_3 suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix275 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_9 ([0, 1661665998633263318, 2651973856216498182, 1688423473088201794, 2525732148663870190, 864494363116626006, 2327530531919020038, 1008187068144018450, 2120628084996006174, 1418066542706861258] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_2_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.l T4_7.l T5_10.l suffix286 = some suffix313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.l T4_7.l T5_10.l ([0, 2327943201125581526, 2562279915665490262, 1886968669634593782, 2769040877667377558, 2985301620870709278, 2535056007124779606, 2588791572020733042, 1976750391421978138, 2967049728000156238, 2534844901059593242, 2022050270328095062, 2292125940037173254, 1310543333296432242, 1436644423493526470, 2706157608735694878, 1, 2192905580663349838, 2355237477488853166, 2057718427750638582, 2354587099859248070, 1319453544026957338, 1400615240681612738, 2633871316387832406, 2958148082054766766, 2165672876800418842, 2336897623771865902] ++ tail) = some tail from by
      intro tail
      rfl) suffix313
  | decide +kernel

theorem ok_root_2_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.l T4_7.l T5_10.r suffix313 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.l T4_7.l T5_10.r ([0, 2886222970711580814, 3299961229078892550, 2103176868232848150, 2463315794684899846, 1, 2769383925429207254, 3048378833404100614, 2894522428074685610, 2255657398688151098, 5, 3354201112635310358, 2805096063383946046, 3192080571250582190, 2678715177257074694, 3137181830375383046, 1630301414662930822, 2039996193996570630, 1, 1, 2607158105471369222, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 2768219805110227926, 3343555851507012658, 1778373033296786938, 2349659435846079474, 3344943688468660230, 3789895020263636998, 2706254374901563750, 3394533668272906246] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_2_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.l T4_7.r T5_10.l suffix362 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.l T4_7.r T5_10.l ([0, 17, 17, 2120663268763501978, 17, 1697852772124762982, 17, 765608044755650594, 1643448833912571322, 1706657558487409970, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_2_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.l T4_7.r T5_10.r suffix373 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.l T4_7.r T5_10.r ([0, 1490687507360712154, 1679839001022997866, 17, 17, 2229119095660479286, 2454457467000480230, 17, 17, 1508701648875821018, 5, 5, 2273882413326738722, 2580215149337011306, 1787695963525719722, 1949992676146439778, 936745435544798762, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 17, 17, 1877997032017683078, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 17, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 828658783311755370, 1782931237808117378, 360284610473773538, 396313815606237810, 1841950265530090594, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 1211464210028766954, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_2_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.r T4_7.l T5_10.l suffix541 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.r T4_7.l T5_10.l ([2696869733174960134] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_2_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.r T4_7.l T5_10.r suffix542 = some suffix557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.r T4_7.l T5_10.r ([0, 3066331289660964870, 1, 3057148108583616974, 3466931694544543774, 3183204917525831894, 1, 1, 1, 1, 1, 3120286472987844614, 3398960581089312774, 3210138769032847366, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix557
  | decide +kernel

theorem ok_root_2_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.r T4_7.r T5_10.l suffix557 = some suffix558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.l T3_2.r T4_7.r T5_10.l ([2346142317471498486] ++ tail) = some tail from by
      intro tail
      rfl) suffix558
  | decide +kernel

theorem ok_root_2_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.r T4_7.r T5_10.r suffix558 = some suffix655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.l T3_2.r T4_7.r T5_10.r ([0, 2715173603764543958, 2949492725900517462, 17, 2499255908264379014, 3003236854115467478, 1, 2742063259982553694, 2895299996564365646, 2687958492096054150, 2967208057489965710, 2345790473406301426, 2517015220318979162, 2931038522647634534, 3156244892437741910, 2678880923887657910, 2850070486378029822, 2643397501782892550, 2841160679420477446, 2067147846882968150, 2292328085823652158, 2985196299091763206, 1, 2679232767411986694, 2877356198455001094, 2589064018247590502, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 2048843168985932890, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 2949149678188953902, 3237257098050420742, 2588958464871506654, 2850237612078629270] ++ tail) = some tail from by
      intro tail
      rfl) suffix655
  | decide +kernel

theorem ok_root_2_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.l T4_7.l T5_10.l suffix655 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.l T4_7.l T5_10.l ([0, 2561699373240468922, 9, 9, 1697167073019074594, 9, 2930774743782490982, 2165505751175226778, 2354656935834789170, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.l T4_7.l T5_10.r suffix666 = some suffix681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.l T4_7.l T5_10.r ([0, 2867785947419653530, 3191399329307178546, 2812710632594519858, 3091037569647908914, 2074823680499693786, 2506211449286695266, 3290399313323148198, 3753250694518813770, 2705537914226300218, 3173007192718956002, 2299485018470226458, 9, 2750108043986778042, 3091467770970249402] ++ tail) = some tail from by
      intro tail
      rfl) suffix681
  | decide +kernel

theorem ok_root_2_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.l T4_7.r T5_10.l suffix681 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.l T4_7.r T5_10.l ([1053838438740956898] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_2_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.l T4_7.r T5_10.r suffix682 = some suffix698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.l T4_7.r T5_10.r ([0, 2363734503875073794, 5, 5, 1152337569388698282, 5, 270212481224514590, 5, 1958621712514701058, 2417220066769876906, 1166427948112160994, 1445378901667895714, 2138159196687137066, 2542600130448595418, 1391159552350927538, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix698
  | decide +kernel

theorem ok_root_2_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.r T4_7.l T5_10.l suffix698 = some suffix699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.r T4_7.l T5_10.l ([2778180018736496886] ++ tail) = some tail from by
      intro tail
      rfl) suffix699
  | decide +kernel

theorem ok_root_2_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.r T4_7.l T5_10.r suffix699 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.r T4_7.l T5_10.r ([0, 3074951401036268438, 3529546811806311134, 3646578829467435054, 4087044029367697478, 3119996193570865766, 3646297732447314390, 3466505358584201222, 3246088186717602078, 3664584560355721222, 9, 3146705607568065722, 3537648795163202954, 3245881478682157806, 3817337452026659358] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_2_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.r T4_7.r T5_10.l suffix714 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_7.r T3_2.r T4_7.r T5_10.l ([2300692904724653210] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_2_7_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.r T4_7.r T5_10.r suffix715 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_7.r T3_2.r T4_7.r T5_10.r ([0, 2705796968912438546, 3056998575378769050, 2363664134594799178, 2597851315486074402, 2903884983571678142, 3165040985610535694, 13, 2849903360761218178, 2903779430714705410, 2579801732546323562, 3084002649869370254, 2066628869344749082, 2345852046593525194, 2894921764832518886, 3300131382354821534, 2543764139057276002, 2822952131766494126, 2624617826779072082, 3056326241390474994, 2102472948686497730, 2462453287942043762, 2876740240697828474, 3371876715400176606, 2525609003218445778, 2858734638473823650] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_2_7_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_2.l T4_7.l T5_10.l suffix741 = some suffix790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_7.l T3_2.l T4_7.l T5_10.l ([0, 1598774018870608014, 1949545453601497094, 792630028493399210, 855680899824903126, 1, 1, 1805939206215598358, 2021989306644455430, 1616559410276803350, 940019219827167622, 720572039934461498, 720572478112966138, 2489958438585917654, 2795851893419810822, 1787695963576918846, 1932039858887688550, 1089868089340575750, 1561964296826224646, 81062956844868658, 1, 1589539154804641798, 972773851465392646, 1193002805004877830, 21, 8179055381746674, 2237757288732049414, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 1238485902283260590, 193156029774499846] ++ tail) = some tail from by
      intro tail
      rfl) suffix790
  | decide +kernel

theorem ok_root_2_7_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.l.l T5_10.r.l suffix791 = some suffix792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.l.l T5_10.r.l ([1831587668192485382] ++ tail) = some tail from by
      intro tail
      rfl) suffix792
  | decide +kernel

theorem ok_root_2_7_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.l.l T5_10.r.r suffix792 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.l.l T5_10.r.r ([2974402573183582214] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_2_7_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.l.r T5_10.r.l suffix793 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.l.r T5_10.r.l ([864677275517763590] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_2_7_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.l.r T5_10.r.r suffix794 = some suffix795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.l.r T5_10.r.r ([1814224970080804922] ++ tail) = some tail from by
      intro tail
      rfl) suffix795
  | decide +kernel

theorem ok_root_2_7_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.l.l T5_10.r.l suffix795 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.l.l T5_10.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel

theorem ok_root_2_7_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.l.l T5_10.r.r suffix796 = some suffix797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.l.l T5_10.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix797
  | decide +kernel

theorem ok_root_2_7_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.l.r T5_10.r.l suffix797 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.l.r T5_10.r.l ([1935824943327703046] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_2_7_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.l.r T5_10.r.r suffix798 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.l.r T5_10.r.r ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 1, 1, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_2_7_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.l.l T5_10.r.l suffix815 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.l.l T5_10.r.l ([1642067182379331590] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_2_7_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.l.l T5_10.r.r suffix816 = some suffix817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.l.l T5_10.r.r ([3473102016308318878] ++ tail) = some tail from by
      intro tail
      rfl) suffix817
  | decide +kernel

theorem ok_root_2_7_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.l.r T5_10.r.l suffix817 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.l.r T5_10.r.l ([108085983030898898] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_2_7_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.l.r T5_10.r.r suffix818 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.l T4_7.l.r T5_10.r.r ([0, 1611241823311761838, 2594662438771104530, 179, 179, 179, 179, 179, 179, 2289423421462813562, 5, 1470515725134208246, 5, 807, 3472687564496836898, 179, 179, 1430728509215097462, 13, 7102670783970974, 1556956841597498366, 1782066441953816582, 2277101773687374102, 179, 179, 807, 2459264462004214934, 898304477256228518, 1541347994115251806, 807, 3233593138015050114, 807, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_2_7_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.l.l T5_10.r.l suffix851 = some suffix852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.l.l T5_10.r.l ([2556046259632394246] ++ tail) = some tail from by
      intro tail
      rfl) suffix852
  | decide +kernel

theorem ok_root_2_7_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.l.l T5_10.r.r suffix852 = some suffix853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.l.l T5_10.r.r ([3672230645282390022] ++ tail) = some tail from by
      intro tail
      rfl) suffix853
  | decide +kernel

theorem ok_root_2_7_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.l.r T5_10.r.l suffix853 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.l.r T5_10.r.l ([0, 807, 179, 179, 179, 807, 179, 179, 179, 807, 807, 807, 179, 807, 807, 807, 179, 807, 807, 807, 179, 807, 807, 807, 179, 807, 807, 807, 807, 807, 807, 807, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_2_7_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.l.r T5_10.r.r suffix886 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.r T3_2.l.r T4_7.l.r T5_10.r.r ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 2299759830855176198, 1, 179, 179, 1, 179, 179, 179, 807, 4165837677000795330, 179, 179, 807, 4607849155432300686, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_2_7_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.l.l T5_10.r.l suffix919 = some suffix920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.l.l T5_10.r.l ([2128403141755486214] ++ tail) = some tail from by
      intro tail
      rfl) suffix920
  | decide +kernel

theorem ok_root_2_7_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.l.l T5_10.r.r suffix920 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.l.l T5_10.r.r ([2667736263614071334] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel

theorem ok_root_2_7_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.l.r T5_10.r.l suffix921 = some suffix922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.l.r T5_10.r.l ([8707999735493278] ++ tail) = some tail from by
      intro tail
      rfl) suffix922
  | decide +kernel

theorem ok_root_2_7_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.l.r T5_10.r.r suffix922 = some suffix923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.l T4_7.l.r T5_10.r.r ([1489209332537791010] ++ tail) = some tail from by
      intro tail
      rfl) suffix923
  | decide +kernel

theorem ok_root_2_7_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.l.l T5_10.r.l suffix923 = some suffix924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.l.l T5_10.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix924
  | decide +kernel

theorem ok_root_2_7_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.l.l T5_10.r.r suffix924 = some suffix925 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.l.l T5_10.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix925
  | decide +kernel

theorem ok_root_2_7_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.l.r T5_10.r.l suffix925 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.l.r T5_10.r.l ([2039170003348156422] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

theorem ok_root_2_7_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.l.r T5_10.r.r suffix926 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.l T3_2.l.r T4_7.l.r T5_10.r.r ([2551679787302219782] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_2_7_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.l.l T5_10.r.l suffix927 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.l.l T5_10.r.l ([1110216472289419322] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_2_7_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.l.l T5_10.r.r suffix928 = some suffix929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.l.l T5_10.r.r ([2060084566803391010] ++ tail) = some tail from by
      intro tail
      rfl) suffix929
  | decide +kernel

theorem ok_root_2_7_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.l.r T5_10.r.l suffix929 = some suffix962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 7612285188811918, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 13, 21, 61269181934480534, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix962
  | decide +kernel

theorem ok_root_2_7_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.l.r T5_10.r.r suffix962 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.l T4_7.l.r T5_10.r.r ([0, 13, 13, 637158188836744358, 13, 1583560625157959990, 13, 1160723637223092770, 1696282556763411158, 807, 13, 807, 13, 807, 2001876421153059542, 807, 1641984274922849234, 13, 13, 13, 13, 13, 1079302601932784342, 13, 807, 13, 13, 13, 807, 13, 807, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_2_7_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.l.l T5_10.r.l suffix994 = some suffix1011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.l.l T5_10.r.l ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1011
  | decide +kernel

theorem ok_root_2_7_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.l.l T5_10.r.r suffix1011 = some suffix1012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.l.l T5_10.r.r ([3563591126002917382] ++ tail) = some tail from by
      intro tail
      rfl) suffix1012
  | decide +kernel

theorem ok_root_2_7_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.l.r T5_10.r.l suffix1012 = some suffix1045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.l.r T5_10.r.l ([0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1045
  | decide +kernel

theorem ok_root_2_7_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.l.r T5_10.r.r suffix1045 = some suffix1078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.l.r T3_2.l.r T4_7.l.r T5_10.r.r ([0, 807, 1, 1521042256253591558, 2038573720583733446, 1, 1, 2065730880506265606, 179, 807, 807, 807, 807, 807, 807, 807, 179, 1, 13, 1965535317086877114, 13, 1, 1, 1, 1, 807, 807, 807, 807, 807, 807, 807, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix1078
  | decide +kernel

theorem ok_root_2_7_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_7.l T3_2.l T4_7.l T5_10.r suffix790 = some suffix1078 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.l T3_2.l T4_7.l T5_10.r suffix791 = some suffix1078
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix919)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix795)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix792)
            · exact ok_root_2_7_10_b17_b0
            · exact ok_root_2_7_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix794)
            · exact ok_root_2_7_10_b17_b2
            · exact ok_root_2_7_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
            · exact ok_root_2_7_10_b17_b4
            · exact ok_root_2_7_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix798)
            · exact ok_root_2_7_10_b17_b6
            · exact ok_root_2_7_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
            · exact ok_root_2_7_10_b17_b8
            · exact ok_root_2_7_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
            · exact ok_root_2_7_10_b17_b10
            · exact ok_root_2_7_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
            · exact ok_root_2_7_10_b17_b12
            · exact ok_root_2_7_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
            · exact ok_root_2_7_10_b17_b14
            · exact ok_root_2_7_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix923)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix921)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
            · exact ok_root_2_7_10_b17_b16
            · exact ok_root_2_7_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix922)
            · exact ok_root_2_7_10_b17_b18
            · exact ok_root_2_7_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix924)
            · exact ok_root_2_7_10_b17_b20
            · exact ok_root_2_7_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix926)
            · exact ok_root_2_7_10_b17_b22
            · exact ok_root_2_7_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix928)
            · exact ok_root_2_7_10_b17_b24
            · exact ok_root_2_7_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix962)
            · exact ok_root_2_7_10_b17_b26
            · exact ok_root_2_7_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1011)
            · exact ok_root_2_7_10_b17_b28
            · exact ok_root_2_7_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1045)
            · exact ok_root_2_7_10_b17_b30
            · exact ok_root_2_7_10_b17_b31

theorem ok_root_2_7_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_2.l T4_7.r T5_10.l suffix1078 = some suffix1093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_7.l T3_2.l T4_7.r T5_10.l ([0, 198155542687319858, 1211464716110373798, 17, 54040054634170586, 8661336655391258, 1026816453475026330, 1107881547302012218, 486385124697843642, 8556718810916914, 594472532555600970, 8424494559578466, 450356422109840946, 423335317906130402, 8784610186684602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1093
  | decide +kernel

theorem ok_root_2_7_10_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.r.l T5_10.r.l suffix1094 = some suffix1095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.r.l T5_10.r.l ([869193269791741102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1095
  | decide +kernel

theorem ok_root_2_7_10_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.r.l T5_10.r.r suffix1095 = some suffix1126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.r.l T5_10.r.r ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 8241058927176122, 394887157286390218, 179, 179, 179, 179, 8003350413011850, 7401874091043974, 8170042560793490, 7858352199617574, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix1126
  | decide +kernel

theorem ok_root_2_7_10_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.r.r T5_10.r.l suffix1126 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.r.r T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel

theorem ok_root_2_7_10_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.r.r T5_10.r.r suffix1127 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.l.l T3_2.l.l T4_7.r.r T5_10.r.r ([8803078134515954] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

theorem ok_root_2_7_10_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.r.l T5_10.r.l suffix1128 = some suffix1159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.l.l T3_2.l.r T4_7.r.l T5_10.r.l ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 17, 179, 179, 1, 179, 179, 1071853333015360778, 179, 17, 179, 1796932357919838758, 179, 17, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix1159
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
