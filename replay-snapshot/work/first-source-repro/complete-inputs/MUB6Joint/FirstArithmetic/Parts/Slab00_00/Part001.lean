import MUB6Joint.FirstArithmetic.Parts.Slab00_00.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_10 : run_root_8 T4_10 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix822 = some suffix1273 := by
  have h12 : allH [] run_root_8 suffix1273 = some suffix1273 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_0.v).add T3_9.v).add v.v) T1_0 T2_0 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

noncomputable def run_root_9_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_0.v).add T3_9.v).add T4_2.v).add v.v) T1_0 T2_0 T3_9 T4_2 v

theorem ok_root_9_2_0 : run_root_9_2 T5_0 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_9_2_1 : run_root_9_2 T5_1 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_9_2_2 : run_root_9_2 T5_2 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_9_2_3 : run_root_9_2 T5_3 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_9_2_4 : run_root_9_2 T5_4 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_9_2_5 : run_root_9_2 T5_5 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_9_2_6 : run_root_9_2 T5_6 suffix1273 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_9_2_7 : run_root_9_2 T5_7 suffix1273 = some suffix1274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_7 ([4556415763749442190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1274
  | decide +kernel

theorem ok_root_9_2_8 : run_root_9_2 T5_8 suffix1274 = some suffix1369 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_2 T5_8 ([0, 3711581816063470814, 3609445706171057290, 0, 4202069013115201682, 21, 21, 3915004660588242418, 3752114212166477666, 4302691945012224998, 4374041376252798250, 3591114407793740266, 3789650349088565426, 4282932004046628658, 21, 4607762227370509562, 21, 3326096448681421146, 4608210369328113122, 2352669008102570138, 3407232599391347118, 0, 13, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3744879425949057278, 0, 3915268543672468490, 3668309436270387490, 1, 4474162239719436294, 3825811701682530402, 3798350471065938234, 4051624009611896402, 4060376070629533402, 13, 3724969470076806618, 1, 4608166873537159566, 13, 4148861987915110762, 4591458333081634362, 4609006538761733874, 13, 2624112040370237486, 1, 2380876854411681798, 13, 2488577440411924242, 3530627902327775710, 3246936473384411558, 13, 13, 1, 2821341818323632134, 13, 13, 4052091770539561462, 3727322424351273678, 2956740694871996754, 3655422746957997594, 3484171526009247626, 13, 4302885975666032718, 4167039115349950894, 4564481704009406138, 13, 2110530159380078846, 13, 2363694909669815714, 13, 2857555951963168910, 3029484016077116810, 3327051546344036690, 4339010393050452918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1369
  | decide +kernel

theorem ok_root_9_2_9_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.l T3_9.l T4_2.l T5_9.l suffix1370 = some suffix1371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.l T3_9.l T4_2.l T5_9.l ([2801247211519126010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1371
  | decide +kernel

theorem ok_root_9_2_9_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.l T3_9.l T4_2.l T5_9.r suffix1371 = some suffix1371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.l T3_9.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1371
  | decide +kernel

theorem ok_root_9_2_9_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.l T3_9.l T4_2.r T5_9.l suffix1371 = some suffix1516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.l T3_9.l T4_2.r T5_9.l ([0, 3697463081575295354, 4391016955544459474, 3760512518874823154, 9, 21, 17, 0, 17, 17, 4057751163383097994, 3742499009439328930, 4364303860758072414, 4237895173802781886, 3895621525690026538, 17, 4373003283058904094, 13, 2999405715675318978, 3616398906991921658, 3269621461188307514, 13, 3350686829548539110, 4103025409410649270, 3787535761022512366, 17, 17, 3544341150177110450, 3287635756937193962, 4057751833329896470, 3679449164419525618, 2756210768904456746, 0, 4607286597810375090, 4228887317897062930, 4608059769350924322, 4607646224281041098, 4427898921819302698, 4535510341032979458, 9, 4608226791703194282, 4336973966785882498, 3994700249425021378, 21, 4580167625193834714, 21, 4535132307037539266, 21, 4607778491992427146, 4454591503614461630, 3, 4608130352868841018, 3, 4220848117666007810, 4292290066796874798, 4392683205059438922, 4482315264106924610, 4030729609034147994, 3625405402421840146, 4607497489915496106, 4282930316423497610, 4607392816553225042, 4228887949197593506, 4608218631499712874, 4607734769233611322, 0, 3877606401306602074, 17, 4607188647223261594, 4183850110875351586, 4481088853534526646, 4120800711974079694, 4607892394257050474, 4607549123416878166, 17, 4192857928755857738, 17, 17, 17, 4607417757840345906, 4472080933413440442, 3, 3008411802769377850, 3, 3553346232266537266, 4012714930567367910, 3553347511389367566, 4589834101005724578, 4607197219356982670, 3332671242236053874, 17, 3805548567346325594, 3458771215968954618, 3805549348442123178, 3490297185883278290, 4598182100735445826, 4093778736810716058, 3554377645545712530, 3377708151739198998, 3816223139950398018, 3851517093835123966, 3490297705809283258, 17, 0, 21, 17, 21, 21, 21, 17, 21, 21, 21, 3841578407890397338, 3544340635167213818, 4427045959815735058, 3976685791272634322, 4418039365600897754, 3994700743345482466, 21, 4607233761726081570, 21, 17, 21, 3796541961014495226, 17, 21, 21, 0, 17, 17, 17, 17, 3643419264488482914, 17, 17, 17, 4183851236306479730, 3841577501736413874, 17, 17, 3940657037160860162, 17, 4608008040813619738, 4418038390878587926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1516
  | decide +kernel

theorem ok_root_9_2_9_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.l T3_9.l T4_2.r T5_9.r suffix1516 = some suffix1537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.l T3_9.l T4_2.r T5_9.r ([0, 17, 0, 17, 17, 2693159631578606282, 3071460754754968098, 2567057094456621906, 1, 3967676924652813918, 1, 17, 3161533443279251850, 17, 1, 3715476153757559814, 1, 2053647119296953718, 3378031378580402174, 17, 3625404247419366598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1537
  | decide +kernel

theorem ok_root_9_2_9_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.l T3_9.r T4_2.l T5_9.l suffix1537 = some suffix1537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.l T3_9.r T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1537
  | decide +kernel

theorem ok_root_9_2_9_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.l T3_9.r T4_2.l T5_9.r suffix1537 = some suffix1537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.l T3_9.r T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1537
  | decide +kernel

theorem ok_root_9_2_9_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.l T3_9.r T4_2.r T5_9.l suffix1537 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.l T3_9.r T4_2.r T5_9.l ([0, 9, 3555629589857717478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_9_2_9_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.l T3_9.r T4_2.r T5_9.r suffix1540 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.l T3_9.r T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_9_2_9_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.r T3_9.l T4_2.l T5_9.l suffix1540 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.r T3_9.l T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_9_2_9_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.r T3_9.l T4_2.l T5_9.r suffix1540 = some suffix1540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.r T3_9.l T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1540
  | decide +kernel

theorem ok_root_9_2_9_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.r T3_9.l T4_2.r T5_9.l suffix1540 = some suffix1541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.r T3_9.l T4_2.r T5_9.l ([4021721547681786042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1541
  | decide +kernel

theorem ok_root_9_2_9_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.r T3_9.l T4_2.r T5_9.r suffix1541 = some suffix1542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.r T3_9.l T4_2.r T5_9.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1542
  | decide +kernel

theorem ok_root_9_2_9_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.r T3_9.r T4_2.l T5_9.l suffix1542 = some suffix1542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.l T2_0.r T3_9.r T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1542
  | decide +kernel

theorem ok_root_9_2_9_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.r T3_9.r T4_2.l T5_9.r suffix1542 = some suffix1542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.l T2_0.r T3_9.r T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1542
  | decide +kernel

theorem ok_root_9_2_9_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.r T3_9.r T4_2.r T5_9.l suffix1542 = some suffix1542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.l T2_0.r T3_9.r T4_2.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1542
  | decide +kernel

theorem ok_root_9_2_9_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.r T3_9.r T4_2.r T5_9.r suffix1542 = some suffix1542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.l T2_0.r T3_9.r T4_2.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1542
  | decide +kernel

theorem ok_root_9_2_9_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.l T3_9.l T4_2.l T5_9.l suffix1542 = some suffix1543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.l T3_9.l T4_2.l T5_9.l ([1595413360123173506] ++ tail) = some tail from by
      intro tail
      rfl) suffix1543
  | decide +kernel

theorem ok_root_9_2_9_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_0.l T3_9.l T4_2.l T5_9.r suffix1543 = some suffix1544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_0.l T3_9.l T4_2.l T5_9.r ([58555109689364254] ++ tail) = some tail from by
      intro tail
      rfl) suffix1544
  | decide +kernel

theorem ok_root_9_2_9_b18_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_2.r.l T5_9.l.l suffix1545 = some suffix1578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_2.r.l T5_9.l.l ([0, 13, 13, 2711615573730101426, 2459009374595303786, 13, 13, 3018352928857479994, 2783769924312591330, 13, 13, 2954458110147086538, 2711175511884278082, 13, 13, 13, 3035575679611542426, 13, 13, 13, 1388014681135351778, 13, 13, 13, 1703684468814887482, 13, 13, 13, 1837970023677093914, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1578
  | decide +kernel

theorem ok_root_9_2_9_b18_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_2.r.l T5_9.l.r suffix1578 = some suffix1605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_2.r.l T5_9.l.r ([0, 2098686125879650970, 17, 2170743513717549546, 1891520105144117850, 2324165268387982414, 2513193307141786782, 2179750858564406558, 17, 2495002480863865250, 17, 2792240364970478546, 2540038536989854706, 13, 977694534179244570, 1040938442950404250, 599321797008902498, 13, 1243749959343328154, 1379139422889536226, 987079965005761450, 13, 1594467780778305722, 1324066999518259546, 13, 1856072382805940922, 1567569328030665570] ++ tail) = some tail from by
      intro tail
      rfl) suffix1605
  | decide +kernel

theorem ok_root_9_2_9_b18_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_2.r.r T5_9.l.l suffix1605 = some suffix1638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_2.r.r T5_9.l.l ([0, 3, 3, 3, 3, 7, 3, 7, 3, 3, 3, 3, 3, 7, 3, 7, 3, 3, 3, 3, 3, 7, 3, 7, 3, 3, 3, 3, 3, 7, 3, 7, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix1638
  | decide +kernel

theorem ok_root_9_2_9_b18_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_2.r.r T5_9.l.r suffix1638 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.l T3_9.l.l T4_2.r.r T5_9.l.r ([0, 3, 3, 3, 3, 3, 11, 3, 11, 3, 3, 3, 3, 3, 11, 3, 11, 3, 3, 3, 3, 3, 11, 3, 11, 3, 3, 3, 3, 3, 11, 3, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_9_2_9_b18_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_2.r.l T5_9.l.l suffix1671 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_2.r.l T5_9.l.l ([2523928938016307994] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_9_2_9_b18_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_2.r.l T5_9.l.r suffix1672 = some suffix1673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_2.r.l T5_9.l.r ([1847729287408098742] ++ tail) = some tail from by
      intro tail
      rfl) suffix1673
  | decide +kernel

theorem ok_root_9_2_9_b18_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_2.r.r T5_9.l.l suffix1673 = some suffix1706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_2.r.r T5_9.l.l ([0, 3573363548477078542, 3500919038015307094, 3754113506213333610, 7, 9, 3474424849349959046, 9, 3619005448672455750, 4086061937858084062, 4139450073564380798, 4257910120606968546, 7, 3870539559821745502, 3897218204447309422, 3988072203165768710, 4023872275996335334, 2659828574722317250, 7, 7, 7, 3002321507301989678, 2776921658110254614, 3209974332726623106, 3065801935686335630, 2974332881310112618, 2703712283686771774, 7, 7, 3154916103818321062, 3010528279959444838, 3628418032709311526, 3565165357851245950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1706
  | decide +kernel

theorem ok_root_9_2_9_b18_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_2.r.r T5_9.l.r suffix1706 = some suffix1739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.l T3_9.l.r T4_2.r.r T5_9.l.r ([0, 3387841018787094302, 3000232229454454782, 7, 11, 3415631810834112166, 1, 3573828629011049782, 3492614181877911166, 3985694453670445046, 3431751244900450182, 7, 11, 3914810519340629974, 1, 4059610750405918230, 4086306815418834870, 7, 11, 7, 11, 2497461012656037662, 2136953071715041278, 2840569117630045710, 11, 2388046893726047542, 1991329904654098030, 7, 11, 2812079659829698110, 2568603813787213622, 3362221843992813270, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix1739
  | decide +kernel

theorem ok_root_9_2_9_b18_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_2.r.l T5_9.l.l suffix1739 = some suffix1740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_2.r.l T5_9.l.l ([2936531672945166266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1740
  | decide +kernel

theorem ok_root_9_2_9_b18_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_2.r.l T5_9.l.r suffix1740 = some suffix1741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_2.r.l T5_9.l.r ([2404930351229741434] ++ tail) = some tail from by
      intro tail
      rfl) suffix1741
  | decide +kernel

theorem ok_root_9_2_9_b18_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_2.r.r T5_9.l.l suffix1741 = some suffix1774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_2.r.r T5_9.l.l ([0, 3413736984917206874, 3098484693408753682, 4039736972244354218, 3, 3976757632685701666, 3544341330758134386, 7, 7, 3395722466316306346, 3152527828899809330, 3814556982520473026, 3449765138035402442, 3850586302987516362, 3499305197330680322, 4535133162620233802, 3976686439870449898, 2531550754520901050, 2305930968769840770, 23, 3, 2829219337830406242, 2612606751342475554, 7, 7, 13, 2603089216079890178, 3188680476174484246, 2855290580640834738, 13, 2882497273685416226, 3607972637576074826, 3395722896114423618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1774
  | decide +kernel

theorem ok_root_9_2_9_b18_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_2.r.r T5_9.l.r suffix1774 = some suffix1806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.r T3_9.l.l T4_2.r.r T5_9.l.r ([0, 2855290090368723098, 17, 3, 15, 3215578249033058978, 2954369247550687962, 15, 11, 17, 3188556157952313218, 17, 3242599786860636722, 17, 3598383805177153890, 3314656835605907898, 2089678721322321770, 1882512872309655578, 3, 3, 2368981363200104938, 2107693128161135210, 3, 3, 2422944939011352506, 17, 2585074259493643770, 2368901236958258914, 2675146775505955234, 2476988117166565874, 2981391249595230266, 2684153347964422378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1806
  | decide +kernel

theorem ok_root_9_2_9_b18_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_2.r.l T5_9.l.l suffix1806 = some suffix1807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_2.r.l T5_9.l.l ([3225821934616845050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1807
  | decide +kernel

theorem ok_root_9_2_9_b18_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_2.r.l T5_9.l.r suffix1807 = some suffix1808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_2.r.l T5_9.l.r ([2810510039507279222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1808
  | decide +kernel

theorem ok_root_9_2_9_b18_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_2.r.r T5_9.l.l suffix1808 = some suffix1834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_2.r.r T5_9.l.l ([0, 4391625359234276606, 4237992798793735622, 4608487629536385826, 4607946678581672998, 5, 21, 4527651298203852206, 5, 21, 4607410400869931970, 21, 3189960306088508186, 3000400103681973194, 3951543365291481586, 7, 5, 5, 3798948090438753266, 3699552239455575246, 5, 5, 3995902174612691394, 3923215771861261010, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1834
  | decide +kernel

theorem ok_root_9_2_9_b18_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_2.r.r T5_9.l.r suffix1834 = some suffix1863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.l T2_0.l.r T3_9.l.r T4_2.r.r T5_9.l.r ([0, 3787535727345638806, 3422743848685542758, 4607304555410881918, 4084772353623600550, 4121408952195882878, 1, 4608271888865951486, 4508787982538817534, 3679449173524724822, 17, 4255909521841372174, 3841578103089572878, 4607744377216089662, 4607260575121325894, 2774797910133701766, 2513184511786032486, 7, 11, 5, 2883323684590722654, 3564083585260461526, 3379066504774426358, 3044644452120665090, 2819261989065817166, 3697464001874254802, 3224585568931920882, 3698611221361073430, 3590124599733394950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1863
  | decide +kernel

theorem ok_root_9_2_9_b18_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_2.r.l T5_9.l.l suffix1863 = some suffix1864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_2.r.l T5_9.l.l ([1096349430498813634] ++ tail) = some tail from by
      intro tail
      rfl) suffix1864
  | decide +kernel

theorem ok_root_9_2_9_b18_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_2.r.l T5_9.l.r suffix1864 = some suffix1865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_2.r.l T5_9.l.r ([114142499837552882] ++ tail) = some tail from by
      intro tail
      rfl) suffix1865
  | decide +kernel

theorem ok_root_9_2_9_b18_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_2.r.r T5_9.l.l suffix1865 = some suffix1898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_2.r.r T5_9.l.l ([0, 349297250999755358, 6706822670934950, 737397268971749382, 7673358026768422, 773084215830853106, 250376388363773642, 513409685728559414, 7, 13, 717519297346978906, 1150937314791415814, 484052829911515142, 13, 1042227070568945474, 2485093785123311622, 7, 13, 7260409595593726, 1, 7857912695603662, 13, 7594849739277778, 8777520532521446, 8302218052412334, 13, 6742024566481790, 1, 7383478117236950, 13, 13, 8435237844508870, 7889407664620294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1898
  | decide +kernel

theorem ok_root_9_2_9_b18_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_2.r.r T5_9.l.r suffix1898 = some suffix1931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.l T3_9.l.l T4_2.r.r T5_9.l.r ([0, 6504074478462274, 6424548872488554, 7303578522460854, 7109798171198594, 6988387123959794, 6723838953474202, 19, 11, 266829481490842922, 5488495596365386, 168492683712020982, 69281176852448246, 618563250502543378, 86848223814240514, 3, 3, 21, 21, 7611407317492582, 21, 7357071818761914, 21, 7958929956857098, 7743219553035794, 6565776255132874, 21, 7128095008219830, 6978303670150186, 6865032093796010, 6715172111910778, 7524009043960994, 7295031461062106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1931
  | decide +kernel

theorem ok_root_9_2_9_b18_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_2.r.l T5_9.l.l suffix1931 = some suffix1932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_2.r.l T5_9.l.l ([1335884634998929890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1932
  | decide +kernel

theorem ok_root_9_2_9_b18_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_2.r.l T5_9.l.r suffix1932 = some suffix1933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_2.r.l T5_9.l.r ([358383614112701502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1933
  | decide +kernel

theorem ok_root_9_2_9_b18_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_2.r.r T5_9.l.l suffix1933 = some suffix1965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_2.r.r T5_9.l.l ([0, 13, 863288149160483394, 1490690597425108738, 7, 13, 1696550389874170918, 2238200087870184130, 1814817682520808386, 13, 1479507242192640554, 1958335484514015034, 7, 5, 2065264983163280330, 2561588499916528250, 2282206959199329098, 13, 13, 531423809225200994, 8944602825307666, 5, 13, 1193452953617553562, 756603738474690890, 13, 13, 477337483961439442, 8646274773661154, 5, 1562185345133451458, 1192819790016682346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1965
  | decide +kernel

theorem ok_root_9_2_9_b18_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_2.r.r T5_9.l.r suffix1965 = some suffix1998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.l T3_9.l.r T4_2.r.r T5_9.l.r ([0, 313611500478880578, 7128913847909330, 19, 11, 1318098513589968126, 872119014044737014, 19, 19, 1105409406285388538, 636762366515936242, 7, 11, 1803853929214123126, 1479401259420097862, 7, 19, 7709198591531202, 7488987146045746, 8451699669985058, 8117190563162090, 296287277452106570, 7889604002921394, 234186113282267674, 8698015565568666, 79292379424930074, 7014531004496282, 8074039256643370, 7717423936489490, 5, 529704774593944498, 755891435856730682, 224405047407024938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1998
  | decide +kernel

theorem ok_root_9_2_9_b18_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_2.r.l T5_9.l.l suffix1998 = some suffix1999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_2.r.l T5_9.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1999
  | decide +kernel

theorem ok_root_9_2_9_b18_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_2.r.l T5_9.l.r suffix1999 = some suffix2000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_2.r.l T5_9.l.r ([1122152770389891266] ++ tail) = some tail from by
      intro tail
      rfl) suffix2000
  | decide +kernel

theorem ok_root_9_2_9_b18_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_2.r.r T5_9.l.l suffix2000 = some suffix2022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_2.r.r T5_9.l.l ([0, 13, 1361037064679171370, 1577926668454764550, 1131551396473053350, 13, 1604614074070284178, 1938742463553172350, 23, 13, 1, 1838084373998133902, 13, 13, 2397423530305909922, 2135761753446684018, 13, 375975458495127750, 13, 764085813847609846, 295403589748085430, 1123291864738141182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2022
  | decide +kernel

theorem ok_root_9_2_9_b18_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_2.r.r T5_9.l.r suffix2022 = some suffix2052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.r T3_9.l.l T4_2.r.r T5_9.l.r ([0, 1067951245456156130, 698330620905612962, 879081184450208406, 716889621486912602, 1325052247868897354, 986965616781969674, 3, 3, 1621542155750680170, 9, 1531355814573196142, 9, 1829050785813346410, 1603554145343576338, 1838040393289045586, 1477259842326480714, 222079358441391274, 9, 276658471533814398, 9, 447602386984138466, 69071320160130962, 6838713171764234, 6609585214793106, 9, 13, 9, 780657653579740346, 537216777123415498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2052
  | decide +kernel

theorem ok_root_9_2_9_b18_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_2.r.l T5_9.l.l suffix2052 = some suffix2053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_2.r.l T5_9.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2053
  | decide +kernel

theorem ok_root_9_2_9_b18_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_2.r.l T5_9.l.r suffix2053 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_2.r.l T5_9.l.r ([1587153339685018402] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_9_2_9_b18_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_2.r.r T5_9.l.l suffix2054 = some suffix2070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.l.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_2.r.r T5_9.l.l ([0, 5, 1947292265399589386, 2452671583420946330, 7, 5, 2605749362835331826, 5, 5, 2559597062551247018, 5, 5, 13, 773260121248634466, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2070
  | decide +kernel

theorem ok_root_9_2_9_b18_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_2.r.r T5_9.l.r suffix2070 = some suffix2098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_9.l.r.v) T1_0.r.r T2_0.l.r T3_9.l.r T4_2.r.r T5_9.l.r ([0, 1685758031847201466, 1379209792278805370, 7, 19, 5, 5, 2371315883260779458, 2082839173839985838, 5, 1901169952250182426, 2288910528652835218, 1964167570785434274, 5, 2487512410026417182, 781220602588682538, 429711133516298706, 223548305462843210, 7049698750134354, 5, 1372079836935232010, 1007138708069030610, 5, 5, 1141394223891855274, 744743205542729858, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2098
  | decide +kernel

theorem ok_root_9_2_9_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_0.l T3_9.l T4_2.r T5_9.l suffix1544 = some suffix2098 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.r T2_0.l T3_9.l T4_2.r T5_9.l suffix1545 = some suffix2098
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1863)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1739)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1671)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1605)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1578)
            · exact ok_root_9_2_9_b18_b0
            · exact ok_root_9_2_9_b18_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1638)
            · exact ok_root_9_2_9_b18_b2
            · exact ok_root_9_2_9_b18_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1673)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1672)
            · exact ok_root_9_2_9_b18_b4
            · exact ok_root_9_2_9_b18_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1706)
            · exact ok_root_9_2_9_b18_b6
            · exact ok_root_9_2_9_b18_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1806)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1741)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1740)
            · exact ok_root_9_2_9_b18_b8
            · exact ok_root_9_2_9_b18_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1774)
            · exact ok_root_9_2_9_b18_b10
            · exact ok_root_9_2_9_b18_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1808)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1807)
            · exact ok_root_9_2_9_b18_b12
            · exact ok_root_9_2_9_b18_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1834)
            · exact ok_root_9_2_9_b18_b14
            · exact ok_root_9_2_9_b18_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1998)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1931)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1865)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1864)
            · exact ok_root_9_2_9_b18_b16
            · exact ok_root_9_2_9_b18_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1898)
            · exact ok_root_9_2_9_b18_b18
            · exact ok_root_9_2_9_b18_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1933)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1932)
            · exact ok_root_9_2_9_b18_b20
            · exact ok_root_9_2_9_b18_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1965)
            · exact ok_root_9_2_9_b18_b22
            · exact ok_root_9_2_9_b18_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2052)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2000)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1999)
            · exact ok_root_9_2_9_b18_b24
            · exact ok_root_9_2_9_b18_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2022)
            · exact ok_root_9_2_9_b18_b26
            · exact ok_root_9_2_9_b18_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2054)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2053)
            · exact ok_root_9_2_9_b18_b28
            · exact ok_root_9_2_9_b18_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2070)
            · exact ok_root_9_2_9_b18_b30
            · exact ok_root_9_2_9_b18_b31

theorem ok_root_9_2_9_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_0.l T3_9.l T4_2.r T5_9.r suffix2098 = some suffix2314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.l.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_0.l T3_9.l T4_2.r T5_9.r ([0, 878209966042033166, 0, 590092148040413182, 860194730530343762, 11, 590522303029180922, 11, 1, 11, 1086049918721048574, 2134713776713525682, 17, 11, 1783431846813546874, 2458973108252183574, 1, 11, 2269820545713810678, 5355806499825818, 21, 5732169795988162, 6493290085021618, 11, 5878928725896222, 11, 46391860099317758, 806152476018567370, 274727488446572978, 11, 374597113296644058, 941260833702702094, 382814188287298830, 11, 568180617068916734, 5221850832367238, 978072249893396478, 0, 1, 11, 1, 1, 1, 11, 1, 1, 690567628574089214, 1, 11, 11, 1, 11, 1, 1459526917069012990, 1, 11, 11, 1, 11, 1, 799187863464595454, 17, 0, 17, 2612094890639059074, 17, 17, 11, 17, 17, 17, 17, 17, 17, 1612296177974740778, 1233993543289710602, 1846484092293868250, 17, 11, 1477187991509043930, 17, 17, 9, 17, 2431951519908260218, 17, 1666338188058504194, 0, 1, 3634412116461833670, 1, 1, 3535333122555325486, 17, 4228887610460249894, 2197765214861508078, 1, 11, 1981591338076700478, 1, 3090550105636413438, 1, 2585074542364539998, 2873304463291849774, 2567059435504561294, 3423113121693179654, 1, 1900999936704696318, 6064028906187394, 0, 21, 21, 21, 21, 21, 11, 21, 5619973068228434, 21, 6239234514576770, 21, 5809337848441258, 21, 11, 6617191258572986, 21, 21, 21, 9, 21, 9, 21, 21, 7171637042374354, 21, 6836594982136538, 6864541749796118, 0, 6978882285591498, 21, 11, 7681225587870410, 322609448147230478, 8697800137310078, 8257583664815774, 24061711409823006, 6152256257506526, 11, 6951579820493762, 1096445740625960486, 1, 11, 349700388770856958, 21, 21, 21, 21, 21, 8345888595278538, 21, 6899829675293170, 21, 7497221030586562, 21, 79265638731750518, 21, 7985687194573730, 7769830871194538, 7619189327351062, 112651477432994690, 0, 9, 572826853486970298, 9, 536324179462539754, 49820942025779914, 15, 257759451495016706, 9, 9, 1324067051564714426, 1206973135330814026, 9, 9, 5976601331443786, 6512458765829810, 9, 9, 9, 329952491621641026, 888699402099629350, 0, 987123946162035806, 446472088996576646, 11, 5567119375187318, 1658788815344508278, 1722340011870789046, 1289862347728363222, 1639670903078222802, 1531338221965933546, 1121404759522491582, 2253052516453326070, 1955608130117180894, 6196829830363794, 6222780031490762, 6846924779731226, 6784969876769186, 5, 574661142668909498, 70196283284921518, 303108898775357818, 222043624446728722, 5, 916046395176131606, 357906131647413902] ++ tail) = some tail from by
      intro tail
      rfl) suffix2314
  | decide +kernel

theorem ok_root_9_2_9_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.l T3_9.r T4_2.l T5_9.l suffix2314 = some suffix2314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.l T3_9.r T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2314
  | decide +kernel

theorem ok_root_9_2_9_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_0.l T3_9.r T4_2.l T5_9.r suffix2314 = some suffix2314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.r.v).add T4_2.l.v).add T5_9.r.v) T1_0.r T2_0.l T3_9.r T4_2.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2314
  | decide +kernel

theorem ok_root_9_2_9_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_0.l T3_9.r T4_2.r T5_9.l suffix2314 = some suffix2327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.l.v) T1_0.r T2_0.l T3_9.r T4_2.r T5_9.l ([0, 2858144841257196758, 3164828608628251642, 2903755817494970078, 3637178753144068986, 3407213319654743302, 5, 1543383575930346614, 2219684153698294562, 1652300506011278518, 2318736390344416438, 5, 2371974761619135306] ++ tail) = some tail from by
      intro tail
      rfl) suffix2327
  | decide +kernel

theorem ok_root_9_2_9_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_0.l T3_9.r T4_2.r T5_9.r suffix2327 = some suffix2335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_9.r.v).add T4_2.r.v).add T5_9.r.v) T1_0.r T2_0.l T3_9.r T4_2.r T5_9.r ([0, 2264028436882767870, 3064631361345167078, 972370745147530878, 260906913590525950, 1958544791029423486, 1966580040342707350, 1480182012609306094] ++ tail) = some tail from by
      intro tail
      rfl) suffix2335
  | decide +kernel

theorem ok_root_9_2_9_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.r T3_9.l T4_2.l T5_9.l suffix2335 = some suffix2335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_9.l.v).add T4_2.l.v).add T5_9.l.v) T1_0.r T2_0.r T3_9.l T4_2.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2335
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_00
