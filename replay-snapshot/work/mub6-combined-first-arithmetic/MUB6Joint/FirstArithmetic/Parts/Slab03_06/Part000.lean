import MUB6Joint.FirstArithmetic.Parts.Slab03_06.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_3.v).add T2_6.v).add v.v) T1_3 T2_6 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_6.v).add T3_0.v).add v.v) T1_3 T2_6 T3_0 v L5

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_1 : run_root_0 T4_1 suffix0 = some suffix0 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix0
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix0 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([0, 2468817017778284602, 0, 1596556815579589654, 0, 13, 1389118588918106778, 13, 1541748395564459810, 2981945899077044346, 0, 9, 880862655289939490, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

noncomputable def run_root_0_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_6.v).add T3_0.v).add T4_3.v).add v.v) T1_3 T2_6 T3_0 T4_3 v

theorem ok_root_0_3_0 : run_root_0_3 T5_0 suffix14 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_0_3_1 : run_root_0_3 T5_1 suffix14 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_1 ([0, 2740320927555263330, 4130671669218522266, 4122600258167379130] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_0_3_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_6.l T3_0.l T4_3.l T5_2.l suffix19 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_6.l T3_0.l T4_3.l T5_2.l ([0, 1884584917137153134, 1596996654950169806, 2344241903848921978, 2164977655869348950, 3172657849482353766, 3227439336199486466] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_0_3_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_6.l T3_0.l T4_3.l T5_2.r suffix26 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_6.l T3_0.l T4_3.l T5_2.r ([0, 9, 2102634250880863018, 2138952288178399730, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_0_3_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_6.l T3_0.l T4_3.r T5_2.l suffix31 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_6.l T3_0.l T4_3.r T5_2.l ([0, 2849721754186685018, 4097236046905875346] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_0_3_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_6.l T3_0.l T4_3.r T5_2.r suffix34 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_6.l T3_0.l T4_3.r T5_2.r ([0, 2904819389164345770, 3710356310682216898, 9, 4449552656730663114] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_0_3_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_6.l T3_0.r T4_3.l T5_2.l suffix39 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_6.l T3_0.r T4_3.l T5_2.l ([3452258445826607754] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_0_3_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_6.l T3_0.r T4_3.l T5_2.r suffix40 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_6.l T3_0.r T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_0_3_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_6.l T3_0.r T4_3.r T5_2.l suffix40 = some suffix41 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_6.l T3_0.r T4_3.r T5_2.l ([4403212403282852554] ++ tail) = some tail from by
      intro tail
      rfl) suffix41
  | decide +kernel

theorem ok_root_0_3_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_6.l T3_0.r T4_3.r T5_2.r suffix41 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_6.l T3_0.r T4_3.r T5_2.r ([3917231485033023706] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_0_3_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_6.r T3_0.l T4_3.l T5_2.l suffix42 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_6.r T3_0.l T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_0_3_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_6.r T3_0.l T4_3.l T5_2.r suffix42 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_6.r T3_0.l T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_0_3_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_6.r T3_0.l T4_3.r T5_2.l suffix42 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_6.r T3_0.l T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_0_3_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_6.r T3_0.l T4_3.r T5_2.r suffix42 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_6.r T3_0.l T4_3.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_0_3_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_6.r T3_0.r T4_3.l T5_2.l suffix42 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.l T2_6.r T3_0.r T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_0_3_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_6.r T3_0.r T4_3.l T5_2.r suffix42 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.l T2_6.r T3_0.r T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_0_3_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_6.r T3_0.r T4_3.r T5_2.l suffix42 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.l T2_6.r T3_0.r T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_0_3_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_6.r T3_0.r T4_3.r T5_2.r suffix42 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_6.r.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.l T2_6.r T3_0.r T4_3.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_0_3_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_6.l T3_0.l T4_3.l T5_2.l suffix42 = some suffix248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_6.l T3_0.l T4_3.l T5_2.l ([0, 1956193910876092946, 0, 13, 9, 13, 1245847825888738258, 9, 2415640236937010438, 9, 13, 13, 13, 13, 13, 13, 1881097265622438878, 13, 9, 2370269989585976162, 2587497957945615938, 13, 13, 13, 13, 2344725885020555922, 2505914540684835082, 0, 1713668034050358026, 1246322814928395090, 1921088557712153170, 1454073149061601874, 2595995328280804574, 2551899997684088046, 2821447576438447058, 2930677020398689342, 13, 1408729478259350162, 1598417078321158530, 2614387932844268598, 2579211789208706018, 2812774637161683762, 2885865350266936106, 2560960490424574670, 839, 1605731177355040698, 839, 839, 839, 839, 839, 13, 936124196861073154, 1696198993828370202, 1089870832169800962, 13, 2516429881421371754, 2839673407807691018, 2922527603422623650, 3099470498666240850, 2983348188625922722, 4094919879348460154, 0, 3599884413283868294, 9, 3771337412089748830, 3682117639444782134, 21, 9, 9, 3690677256121752742, 9, 3959482105196592494, 3681598867525438346, 4275116254143978550, 843, 4607858846181563814, 9, 21, 4582238657499990842, 3915136601939860590, 9, 4113663975093181218, 3898589385642404258, 9, 21, 9, 2155768464035620770, 3057451561543873706, 9, 3970708895929116394, 13, 0, 13, 13, 13, 839, 13, 2136109196651686234, 13, 839, 13, 13, 13, 13, 13, 13, 13, 13, 13, 61136874276478982, 13, 2072245164376593374, 13, 2109078803039752382, 1, 13, 13, 2991573225568215830, 0, 1226901043578750410, 839, 1272271291793920982, 839, 839, 839, 839, 839, 13, 269908112358154526, 1, 1, 13, 2318685301173199470, 2767334425556939978, 2670545592796143622, 1, 520890304219021318, 1, 1, 2360361192789795646, 839, 2612808908545777670, 839, 1, 13, 2146601592867692550, 1, 1, 3670442326449923906, 0, 13, 9, 3679449628346985250, 3063814912019162678, 4354988764617354218, 9, 13, 3708462393313872090, 3922643028735281034, 3422743797717313482, 4382009877303915786, 4012714777202542906, 4607637634631321690, 13, 4608364342519296758, 9, 4607454382422090946, 0, 4138816773276056138, 839, 863, 839, 4607383587356166962, 4608521478242208258, 4607840529232980482, 4608908068626008274, 4148703658718640410, 3537726645750592302, 4608417974578419554, 4254471930567733394, 21, 9, 21, 4609392059590117418, 3697463272184473186, 839, 4201866207514240066, 839, 4309952163764627570, 4608068188229084970, 4607338955126179682, 4608494369571087882, 4418040010991092734, 4609111298074013830, 4607771179570528742, 4285467156363984902, 4607541762886166418, 4608688475655997002, 4607946014083196546, 4609048737844127026, 13, 3137639938235940870, 4159033715687219966, 4608830712745263718, 4609850135393222958] ++ tail) = some tail from by
      intro tail
      rfl) suffix248
  | decide +kernel

theorem ok_root_0_3_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.r T2_6.l T3_0.l T4_3.l T5_2.r suffix248 = some suffix412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.r T2_6.l T3_0.l T4_3.l T5_2.r ([0, 0, 9, 900253144138959746, 9, 9, 9, 206716685768518082, 261207872675891202, 999796764421441290, 2147194940304845258, 9, 801639759190378298, 9, 1544292720060541050, 0, 1035826862260267586, 1391610017632987306, 1508704149344520362, 17, 2444538017287326458, 9, 2724226923257965106, 2616588188095236314, 1310546482445928826, 17, 9, 2733278326316026258, 17, 765610305708508810, 1220472794365322794, 1220473301539923306, 1472674055964075370, 839, 2238285720838989650, 843, 2400414981451368042, 1098876789672887826, 1409624184751515098, 1427639107577709858, 2382120700684085202, 9, 2589567277835847298, 2472472906109298202, 2112185055994390226, 9, 0, 9, 9, 9, 3362836041313855938, 9, 843, 3454019249275778978, 9, 9, 9, 3566065157796980794, 9, 9, 9, 2039241156363192154, 2679560904057619714, 9, 0, 8487273115989234, 8952895310476134, 855681156123030610, 1993733980703250330, 1835532764481045574, 1950055164500735306, 612488064642319166, 2102985493308245186, 9, 8231581994856542, 179649344955944966, 702558425866686854, 1912378376346137326, 1726966725255099122, 5, 1, 1958641092630777862, 1418595915454739482, 0, 468372241591009950, 1044832074503304134, 918731732166779398, 1274515402322563910, 839, 2031119700623701130, 839, 2184241847809315822, 882703596027306654, 1265508688013095830, 1184444393389171214, 1427638051494974230, 2166228887387702158, 2175235249359066194, 2346372460715008718, 2274314226760913854, 522010474048901126, 864687828003164502, 900330117223755782, 1071853213461377302, 839, 1859806761754554902, 839, 1950054367193198918, 1, 1, 1, 1985732716078379014, 2004098163521909150, 2120849226475106310, 2076155603234500942, 2175234880256578286, 0, 3425516922881443914, 9, 9, 3537860035247862866, 5, 4609047985324226290, 3817866171152069278, 3075128289669150146, 0, 839, 3282829463707751914, 839, 3201623933563983202, 9, 9, 4610076621367515026, 3836033346454263514, 3565985846931646002, 9, 3971968785932473410, 3346170207113057426, 9, 4493335243950786306, 9, 839, 2985196073691116486, 839, 2940133680934032278, 4609452099149501882, 3736677077990749610, 4456663680347157722, 3574600268353418578, 3737245069992784158, 3129742355867890366, 3719538114364862470, 3075699066273608302, 4609980139272983786, 9, 4610287607777645526, 3746084499544953994, 3566318746148303906, 2255924094693658638, 2868315715552641030, 2679638523572121950, 9, 4584010340101394542, 4053156398110667254] ++ tail) = some tail from by
      intro tail
      rfl) suffix412
  | decide +kernel

theorem ok_root_0_3_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.r T2_6.l T3_0.l T4_3.r T5_2.l suffix412 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.r T2_6.l T3_0.l T4_3.r T5_2.l ([0, 3073807048358500218, 0, 5, 1967799496230312106, 5, 3073903821580147394, 3444583803266276106, 3908761732742388066, 3354740732358302250, 1930350767252706882, 1463668687118308326, 5, 2130200659135222494, 3190786495166290034, 843, 3546904563472668442, 4008200920948716642, 1670834394212651990, 3119195153936422842, 3346173029071213986, 3656920682388452434, 4386336233412891398, 4311795288739158146, 0, 3960778433985780798, 4132811432809700266, 5, 4610553109256166090, 21, 21, 21, 3925865958434642658, 21, 4527765824487824042, 843, 21, 4610394282087696314, 21, 4609532539396803098, 21, 21, 4312173687383005634, 4475520247885994098, 21, 4610821244450801434, 21, 21, 21, 4610420653870384594, 4071252930098074134, 4610628383163958586, 3969425352577069062, 0, 1470904665041785006, 1211044346755727366, 1, 1832496530781544454, 863, 843, 4060042419641520198, 863, 1, 3335271704002826702, 2985691022137933830, 3264825645785104390, 1, 2865787975434371078, 863, 1, 2741277422638448646, 1, 3853833630218313734, 4608398953549177798, 0, 863, 847, 4608812120628106658, 863, 21, 4609241933966108610, 21, 4609505503538718434, 4608980151920211418, 4502683808022220806, 4609392954481161402, 4610715228330320622, 21, 4609655590570936106, 21, 21, 4607603036684673582, 855, 4608288496432071022, 4312566610166423558, 4607804744564303450, 4608872219620910354, 21, 4609188561402127434, 4608452151274234046, 4105665772690014214, 1, 4051824574070317062, 21, 4609365045332722762, 21, 4609619844561109902, 4608970115773555502, 0, 21, 4610358287196513078, 4610472421909054158, 21, 21, 21, 4610802867540632158, 21, 4608785011906855166, 4303787886151188486, 4339974849753104390, 21, 4609443407808029622, 21, 1, 21, 21, 21, 1, 4609287461520359918, 4610104518416490734, 4610297603410698422] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_0_3_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.r T2_6.l T3_0.l T4_3.r T5_2.r suffix543 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.r T2_6.l T3_0.l T4_3.r T5_2.r ([0, 0, 17, 3120991690024306962, 17, 3400214407846373330, 17, 1643811202949883002, 17, 17, 843, 2607580264014988698, 3139005174927099074, 17, 17, 2823754038022071666, 17, 17, 2769709816232133994, 3656918943439725486, 0, 3809197750275033610, 3611531170491664610, 4296008099725830466, 3890991335261923346, 9, 9, 4520537170210908666, 4268774734338558186, 3665153248770820490, 9, 4079844581856356562, 9, 4224002955829274522, 3512548229385328330, 4305111395141600882, 3494349113400387146, 4610454990612826370, 4016388437521180650, 4610573454820190234, 3899215682825217882, 3980870732717713178, 3584861133173876314, 4323451618141103586, 3683913713744479658, 4349391794436597898, 9, 4610828841913706426, 4106706720756958978, 3692586661481313826, 4449024273644053762, 3647225210457613762, 3373193475961856870, 4458243681809605786, 4089264334196192458, 4611391947022672830, 0, 1346573310421180790, 1526716741121643206, 1760904136996176118, 17, 843, 2373392791925846870, 2868788794338836838, 2580505418072912622, 1, 2571552098871951910, 2427436391029977910, 2823753373355557262, 17, 1, 1310543796277661886, 1, 1, 22378308041388038, 2139143858850443550, 2507964452116459526, 2346142316101210454, 1, 2211263420483326190, 1, 1, 2841696604064854558, 3656470085703147526, 3147510370545062566, 0, 843, 3192493589430342922, 843, 3219409634388522186, 4556244249065059994, 3709914965121119850, 4322109845482112522, 3637822187017156114, 4107278621556675334, 3346046984979321890, 4080142520530403990, 3345879859593401334, 4610652739824649730, 3890384405313836506, 4610766840320042298, 3800242044399605122, 855, 2949096899991892862, 3462225782954635758, 2994071323815596910, 4177625221843793026, 3484554664370132242, 4024617184024278090, 3444022267950159074, 3656487582645743622, 3066586314246312550, 3656434720531951646, 3093502359145747046, 4448316188114965326, 3628973317395240018, 4250201785378214694, 3574894937763001386, 3575000490761835562, 4214225765353317014, 3565826166142088250, 3327585425331838982, 3193048233068089454, 4610987369945976910, 4088903428983984606, 4610978222223286334, 3971528364261569102] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_0_3_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_6.l T3_0.r T4_3.l T5_2.l suffix670 = some suffix676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_6.l T3_0.r T4_3.l T5_2.l ([0, 4555155753372887394, 4607937122113718202, 21, 4608653119728494114, 4609365843428992154] ++ tail) = some tail from by
      intro tail
      rfl) suffix676
  | decide +kernel

theorem ok_root_0_3_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.r T2_6.l T3_0.r T4_3.l T5_2.r suffix676 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.r T2_6.l T3_0.r T4_3.l T5_2.r ([0, 9, 9, 4609716342691763570, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_0_3_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.r T2_6.l T3_0.r T4_3.r T5_2.l suffix682 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.r T2_6.l T3_0.r T4_3.r T5_2.l ([0, 21, 21, 21, 21, 4609101162625885482, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_0_3_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.r T2_6.l T3_0.r T4_3.r T5_2.r suffix692 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.l.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.r T2_6.l T3_0.r T4_3.r T5_2.r ([0, 4610411062023030554, 9, 4610533804185519690, 3917089344211248754, 9, 21, 4609944569297114258, 3961874651951633746, 4438930757421868106, 3826705090873455930, 4609575279351887338, 21, 13, 4610279335904879494, 4421650831753188286, 4610393359120196358, 4196321317344130006, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_0_3_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_6.r T3_0.l T4_3.l T5_2.l suffix712 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_6.r T3_0.l T4_3.l T5_2.l ([4231882490666852358] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_0_3_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.r T2_6.r T3_0.l T4_3.l T5_2.r suffix713 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.l.v).add T4_3.l.v).add T5_2.r.v) T1_3.r T2_6.r T3_0.l T4_3.l T5_2.r ([3818153452873048358] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_0_3_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.r T2_6.r T3_0.l T4_3.r T5_2.l suffix714 = some suffix715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.l.v).add T4_3.r.v).add T5_2.l.v) T1_3.r T2_6.r T3_0.l T4_3.r T5_2.l ([4295046625457381382] ++ tail) = some tail from by
      intro tail
      rfl) suffix715
  | decide +kernel

theorem ok_root_0_3_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.r T2_6.r T3_0.l T4_3.r T5_2.r suffix715 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.l.v).add T4_3.r.v).add T5_2.r.v) T1_3.r T2_6.r T3_0.l T4_3.r T5_2.r ([4331545179814879238] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_0_3_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_6.r T3_0.r T4_3.l T5_2.l suffix716 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.r.v).add T4_3.l.v).add T5_2.l.v) T1_3.r T2_6.r T3_0.r T4_3.l T5_2.l ([4609876600361018070] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_0_3_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.r T2_6.r T3_0.r T4_3.l T5_2.r suffix717 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.r.v).add T4_3.l.v).add T5_2.r.v) T1_3.r T2_6.r T3_0.r T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_0_3_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.r T2_6.r T3_0.r T4_3.r T5_2.l suffix717 = some suffix718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.r.v).add T4_3.r.v).add T5_2.l.v) T1_3.r T2_6.r T3_0.r T4_3.r T5_2.l ([4610043168529097262] ++ tail) = some tail from by
      intro tail
      rfl) suffix718
  | decide +kernel

theorem ok_root_0_3_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.r T2_6.r T3_0.r T4_3.r T5_2.r suffix718 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_6.r.v).add T3_0.r.v).add T4_3.r.v).add T5_2.r.v) T1_3.r T2_6.r T3_0.r T4_3.r T5_2.r ([4610490995852550758] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_0_3_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_6.v).add T3_0.v).add T4_3.v).add T5_2.v) T1_3 T2_6 T3_0 T4_3 T5_2 suffix18 = some suffix719 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_6 T3_0 T4_3 T5_2 suffix19 = some suffix719
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix39)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix31)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix26)
            · exact ok_root_0_3_2_b0
            · exact ok_root_0_3_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix34)
            · exact ok_root_0_3_2_b2
            · exact ok_root_0_3_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix40)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix40)
            · exact ok_root_0_3_2_b4
            · exact ok_root_0_3_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix41)
            · exact ok_root_0_3_2_b6
            · exact ok_root_0_3_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
            · exact ok_root_0_3_2_b8
            · exact ok_root_0_3_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
            · exact ok_root_0_3_2_b10
            · exact ok_root_0_3_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
            · exact ok_root_0_3_2_b12
            · exact ok_root_0_3_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix42)
            · exact ok_root_0_3_2_b14
            · exact ok_root_0_3_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix712)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix670)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix412)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix248)
            · exact ok_root_0_3_2_b16
            · exact ok_root_0_3_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix543)
            · exact ok_root_0_3_2_b18
            · exact ok_root_0_3_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix682)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix676)
            · exact ok_root_0_3_2_b20
            · exact ok_root_0_3_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix692)
            · exact ok_root_0_3_2_b22
            · exact ok_root_0_3_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix716)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix714)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix713)
            · exact ok_root_0_3_2_b24
            · exact ok_root_0_3_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix715)
            · exact ok_root_0_3_2_b26
            · exact ok_root_0_3_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix717)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix717)
            · exact ok_root_0_3_2_b28
            · exact ok_root_0_3_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix718)
            · exact ok_root_0_3_2_b30
            · exact ok_root_0_3_2_b31

theorem ok_root_0_3_3 : run_root_0_3 T5_3 suffix719 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_3 ([0, 9, 3030918645336738050, 2634540537171555826, 3291607965663196362, 3881122119722120602] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_0_3_4 : run_root_0_3 T5_4 suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_0_3_5 : run_root_0_3 T5_5 suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_0_3_6 : run_root_0_3 T5_6 suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_0_3_7 : run_root_0_3 T5_7 suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_0_3_8 : run_root_0_3 T5_8 suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_0_3_9 : run_root_0_3 T5_9 suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_0_3_10 : run_root_0_3 T5_10 suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_0_3_11 : run_root_0_3 T5_11 suffix725 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix14 = some suffix725 := by
  have h12 : allH [] run_root_0_3 suffix725 = some suffix725 := rfl
  have h11 := prepend (f := run_root_0_3) ok_root_0_3_11 h12
  have h10 := prepend (f := run_root_0_3) ok_root_0_3_10 h11
  have h9 := prepend (f := run_root_0_3) ok_root_0_3_9 h10
  have h8 := prepend (f := run_root_0_3) ok_root_0_3_8 h9
  have h7 := prepend (f := run_root_0_3) ok_root_0_3_7 h8
  have h6 := prepend (f := run_root_0_3) ok_root_0_3_6 h7
  have h5 := prepend (f := run_root_0_3) ok_root_0_3_5 h6
  have h4 := prepend (f := run_root_0_3) ok_root_0_3_4 h5
  have h3 := prepend (f := run_root_0_3) ok_root_0_3_3 h4
  have h2 := prepend (f := run_root_0_3) ok_root_0_3_2 h3
  have h1 := prepend (f := run_root_0_3) ok_root_0_3_1 h2
  have h0 := prepend (f := run_root_0_3) ok_root_0_3_0 h1
  exact h0

theorem ok_root_0_4 : run_root_0 T4_4 suffix725 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([0, 0, 3783020058877155514, 4610627449054507326, 0, 4061068193944027886, 3538707811597747282, 0, 21, 0, 4204787557582316642, 13, 21, 4025105367010653166, 4610653298799542702, 0, 3318260128090645730, 3637712236173079954, 1715189766870059698] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix744 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix744 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix744 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix744 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix744 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_0_10 : run_root_0 T4_10 suffix744 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_0_11 : run_root_0 T4_11 suffix744 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix744 := by
  have h12 : allH [] run_root_0 suffix744 = some suffix744 := rfl
  have h11 := prepend (f := run_root_0) ok_root_0_11 h12
  have h10 := prepend (f := run_root_0) ok_root_0_10 h11
  have h9 := prepend (f := run_root_0) ok_root_0_9 h10
  have h8 := prepend (f := run_root_0) ok_root_0_8 h9
  have h7 := prepend (f := run_root_0) ok_root_0_7 h8
  have h6 := prepend (f := run_root_0) ok_root_0_6 h7
  have h5 := prepend (f := run_root_0) ok_root_0_5 h6
  have h4 := prepend (f := run_root_0) ok_root_0_4 h5
  have h3 := prepend (f := run_root_0) ok_root_0_3 h4
  have h2 := prepend (f := run_root_0) ok_root_0_2 h3
  have h1 := prepend (f := run_root_0) ok_root_0_1 h2
  have h0 := prepend (f := run_root_0) ok_root_0_0 h1
  exact h0

theorem ok_root_1 : run_root T3_1 suffix744 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([4607990659105925674, 0, 4609786548470273426, 0, 0, 4322417707738700866] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix750 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix750 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix750 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix750 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 3825344250326769470, 0, 0, 0, 2450511487868751134] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix756 = some suffix791 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 0, 0, 5, 5, 0, 9, 1, 3324517416839884742, 3599944865896472294, 3510066275898367542, 3279960790891347966, 9, 9, 9, 9, 9, 0, 2748615044645776430, 2640766096560614630, 0, 0, 1, 1, 3681757119931080702, 9, 0, 1, 2442774864493383046, 8176310479064118, 7698095742413490, 5887456758038206, 1495202603161439318, 2071662994737663118] ++ tail) = some tail from by
      intro tail
      rfl) suffix791
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix791 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 5, 5, 0, 5, 0, 0, 0, 0, 4740808384064822, 0, 0, 265720544973745502, 1756411476432251506, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix808 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([528086636246592606, 0, 1351088407591995490, 0, 5827272235928226, 0, 17, 13, 0, 17, 1981592450005034738, 3967679001448718966, 0, 2828267930156673602, 3073683470459868442] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix823 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([1772021316150089150, 1883731697188297058, 0, 3778536801799511018, 3264295444863259106] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix828 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([13, 1209344040758755990, 7164080765322506] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix831 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2780264681252255222, 1353142568122828706, 0, 13, 13, 0, 13, 0, 13, 13, 331581916893317906, 13, 7023317389346690, 13, 763223794057299978, 0, 13, 13, 13, 13, 13, 647858635241226566, 0, 0, 2298872103883715594, 0, 0, 13, 745895491200064402, 5, 1016630404129495866, 0, 125203584392522746, 387309152009583418, 2630030183901434966, 0, 0, 13, 13, 1606751523073196822, 1416536012674594826, 629356055520573234, 13, 349350026606077090, 1, 386179268744142878, 0, 8021612919998586, 8759535131633642, 126099833317254730, 729580813098313306, 7950901241963602, 36027390671929414, 675537283183866590, 0, 1508432610500547610, 1, 0, 1508703669579375722, 1562561761262624774, 0, 198156014035875210, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_3.v).add T2_6.v) T1_3 T2_6 L3 L4 L5 suffix0 = some suffix895 := by
  have h12 : allH [] run_root suffix895 = some suffix895 := rfl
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


end MUB6Joint.Seed0Native.Slab03_06
