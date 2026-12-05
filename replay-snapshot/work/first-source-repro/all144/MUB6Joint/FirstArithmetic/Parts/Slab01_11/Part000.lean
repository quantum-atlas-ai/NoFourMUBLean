import MUB6Joint.FirstArithmetic.Parts.Slab01_11.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_1.v).add T2_11.v).add v.v) T1_1 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([8037251021917798, 8529394563976326, 0, 8599505207479966, 0, 314571531841974270, 8906788735405454, 881900691426209158] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix8 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([7698472793214470, 0, 21, 0, 21, 0, 0, 8151488604793666, 0, 2038670486965111578] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix18 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 3952201967748938918, 0, 3745018887964466130, 0, 5, 548163728700357154, 13, 2020576923685874154] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix28 = some suffix42 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([1554908308638760958, 0, 0, 0, 2345530162061344774, 0, 0, 2579246795805892614, 3407161149139982658, 3037997874659989314, 2758986247169905382, 7688583719949938, 1272909017046280570, 1444160151982446778] ++ tail) = some tail from by
      intro tail
      rfl) suffix42
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix42 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 0, 0, 0, 3012907777205493830, 2363904818191335430, 4033382110978668250, 3547921521006014470, 2660460680055504902, 3465840281398547730, 2957329305606647814] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix54 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3518738959339362546, 0, 0, 3672650319278525122, 0, 13, 9, 3354021676458186906, 0, 4609390555604034558, 3371806346035610882, 2651345116398264678, 3355177581880033286, 1, 2597473796869248666, 9, 2066859479382627338, 1300896137406849334, 2676467569816877906, 0, 1615413551227213994, 512679117859410894, 0, 2704896980485488646, 1281672697013564482, 2076155560784362998, 0, 13, 2461736173444401370, 2561980847373699458, 0, 13, 13, 2562464632947942102, 1814779821555900422, 1562612739691718354, 909107996600902706, 13, 13, 1400616446937978082, 594472560936575382, 1125896478525040082, 486385739980776246, 990637994293741346, 1017431108729445974, 296086214930508570, 8115773530622482, 1229058032206355090, 0, 198032605483063442, 9, 8925100373092466, 8345039278917274, 396314958494856866, 8618586022065242, 153120165990446834, 8574227222881594, 8284076151675074, 7932335560845178, 8187998009906762, 8521939954710482, 8161317388355210, 198155526067919658, 0, 13, 13, 8995880973068106, 8547572438083026, 8248702570817690, 21, 8416146115282898, 8134739967469250, 21, 1337565352637244730, 405321642588444530, 8916579199764466, 0, 1345974847131459886, 0, 8275331926303742, 9, 0, 8301470912922802, 21, 414326928718098006, 0, 8142943028258954, 0, 2191476213781810310, 764648770049015422, 0, 1714421245148528006] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix146 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2461129241915660866, 2992501220732398854, 3924729669179125758, 3988116046878874950, 5, 0, 2895170327766511622, 1777944063933158890, 0, 1, 1035088277847756806, 2831715130004216950, 0, 1796933454908244198, 1598125190049437946, 0, 5, 8935739182805710, 324257492811675074, 8785780081476566, 8487370064778538, 8742211596859106, 8363919568676250, 8566534650655882, 450358066979256762, 0, 8706305814062218, 8574810754967306, 8284539828274658, 8222812441110050, 8434369762215146, 0, 1, 8425685661442782, 0, 8477736379016006, 8108652424324330, 21, 8276048799720382, 1, 8338222582833534, 0, 8196260735321882, 0, 7959161469961562, 2586711061917891886, 3433018835595997182, 3645129363912994206, 4050691804139424730] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix195 = some suffix207 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 4140691113408925694, 4321127031271824854, 4958015064370910, 354289042241986254, 13, 0, 2550998924566195238, 3887728363462651902, 3690226975787592910, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix207
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix207 = some suffix217 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 5726049876453330, 0, 13, 1560492870558433438, 0, 21, 6909071494816810, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix217
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix217 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([1155582320620242914, 0, 13, 1344970998866199414, 0, 21, 7278266739787970, 0, 13, 21, 8126720760546434, 21, 13, 21, 8874379497809770, 8442654016055570, 0, 21, 378300824130526194, 8995802878737590, 0, 0, 0, 0, 8609075929875842, 288227896111900682, 0, 21, 21, 17, 0, 17, 0, 621493924662667994, 21, 17, 17, 1211465681444158418, 1265507172743826290, 0, 21, 576457056988867578, 1283521597090163522, 711565139387479230] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix261 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([2885544516210015010, 0, 0, 1751897953712848142, 1427637931099446398, 17, 0, 1373594525486799810, 1562745177260772266, 1247493117286435942, 1571752393092098850, 1382602972820114378] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix273 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1071283067258134526, 1814948537281461654, 1678666741918707566, 2543766888698772798, 3791325738519534218, 2436392208082754862, 8009794386996342] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_1.v).add T2_11.v) T1_1 T2_11 L3 L4 L5 suffix0 = some suffix280 := by
  have h12 : allH [] run_root suffix280 = some suffix280 := rfl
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


end MUB6Joint.Seed0Native.Slab01_11
