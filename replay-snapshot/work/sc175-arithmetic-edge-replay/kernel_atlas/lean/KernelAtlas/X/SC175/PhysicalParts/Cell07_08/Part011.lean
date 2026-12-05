import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_08.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_10_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.r T2_8.r T3_1.r T4_10.r T5_1.r suffix13866 = some suffix13967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_8.r.v).add T3_1.r.v).add T4_10.r.v).add T5_1.r.v) T1_7.r T2_8.r T3_1.r T4_10.r T5_1.r ([0, 3057010275071788602, 9, 3934874373165405538, 9, 0, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 2723805552607151634, 0, 315, 127, 127, 127, 315, 127, 127, 0, 127, 315, 315, 315, 315, 315, 315, 315, 127, 127, 127, 127, 127, 547, 315, 315, 315, 315, 315, 315, 315, 315, 315, 315, 127, 127, 127, 127, 315, 315, 315, 315, 3601704706223932714, 3943415405259601794, 9, 9, 3880787016783091410, 0, 127, 315, 315, 315, 127, 127, 127, 127, 127, 127, 315, 127, 315, 315, 315, 9, 9, 4105756192566212602, 3592653363295159946, 3871436761310435474] ++ tail) = some tail from by
      intro tail
      rfl) suffix13967
  | decide +kernel

theorem ok_root_1_10_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_8.v).add T3_1.v).add T4_10.v).add T5_1.v) T1_7 T2_8 T3_1 T4_10 T5_1 suffix7830 = some suffix13967 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_8 T3_1 T4_10 T5_1 suffix7831 = some suffix13967
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11500)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8500)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7988)
            · exact ok_root_1_10_1_b0
            · exact ok_root_1_10_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8070)
            · exact ok_root_1_10_1_b2
            · exact ok_root_1_10_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8346)
            · exact ok_root_1_10_1_b4
            · exact ok_root_1_10_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8499)
            · exact ok_root_1_10_1_b6
            · exact ok_root_1_10_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9463)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9015)
            · exact ok_root_1_10_1_b8
            · exact ok_root_1_10_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9453)
            · exact ok_root_1_10_1_b10
            · exact ok_root_1_10_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10409)
            · exact ok_root_1_10_1_b12
            · exact ok_root_1_10_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11398)
            · exact ok_root_1_10_1_b14
            · exact ok_root_1_10_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11785)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11576)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11573)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11572)
            · exact ok_root_1_10_1_b16
            · exact ok_root_1_10_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11576)
            · exact ok_root_1_10_1_b18
            · exact ok_root_1_10_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11749)
            · exact ok_root_1_10_1_b20
            · exact ok_root_1_10_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11784)
            · exact ok_root_1_10_1_b22
            · exact ok_root_1_10_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12086)
            · exact ok_root_1_10_1_b24
            · exact ok_root_1_10_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12213)
            · exact ok_root_1_10_1_b26
            · exact ok_root_1_10_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13136)
            · exact ok_root_1_10_1_b28
            · exact ok_root_1_10_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13866)
            · exact ok_root_1_10_1_b30
            · exact ok_root_1_10_1_b31

theorem ok_root_1_10_2 : run_root_1_10 T5_2 suffix13967 = some suffix13969 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_2 ([0, 2876220026247899250] ++ tail) = some tail from by
      intro tail
      rfl) suffix13969
  | decide +kernel

theorem ok_root_1_10_3 : run_root_1_10 T5_3 suffix13969 = some suffix13969 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13969
  | decide +kernel

theorem ok_root_1_10_4 : run_root_1_10 T5_4 suffix13969 = some suffix13969 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13969
  | decide +kernel

theorem ok_root_1_10_5 : run_root_1_10 T5_5 suffix13969 = some suffix13969 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13969
  | decide +kernel

theorem ok_root_1_10_6 : run_root_1_10 T5_6 suffix13969 = some suffix13969 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13969
  | decide +kernel

theorem ok_root_1_10_7 : run_root_1_10 T5_7 suffix13969 = some suffix13969 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13969
  | decide +kernel

theorem ok_root_1_10_8 : run_root_1_10 T5_8 suffix13969 = some suffix13969 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13969
  | decide +kernel

theorem ok_root_1_10_9 : run_root_1_10 T5_9 suffix13969 = some suffix13969 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13969
  | decide +kernel

theorem ok_root_1_10_10 : run_root_1_10 T5_10 suffix13969 = some suffix13969 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix13969
  | decide +kernel

theorem ok_root_1_10_11 : run_root_1_10 T5_11 suffix13969 = some suffix13972 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_10 T5_11 ([0, 2361962090164144538, 3689393683009391418] ++ tail) = some tail from by
      intro tail
      rfl) suffix13972
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix3137 = some suffix13972 := by
  have h12 : allH [] run_root_1_10 suffix13972 = some suffix13972 := rfl
  have h11 := prepend (f := run_root_1_10) ok_root_1_10_11 h12
  have h10 := prepend (f := run_root_1_10) ok_root_1_10_10 h11
  have h9 := prepend (f := run_root_1_10) ok_root_1_10_9 h10
  have h8 := prepend (f := run_root_1_10) ok_root_1_10_8 h9
  have h7 := prepend (f := run_root_1_10) ok_root_1_10_7 h8
  have h6 := prepend (f := run_root_1_10) ok_root_1_10_6 h7
  have h5 := prepend (f := run_root_1_10) ok_root_1_10_5 h6
  have h4 := prepend (f := run_root_1_10) ok_root_1_10_4 h5
  have h3 := prepend (f := run_root_1_10) ok_root_1_10_3 h4
  have h2 := prepend (f := run_root_1_10) ok_root_1_10_2 h3
  have h1 := prepend (f := run_root_1_10) ok_root_1_10_1 h2
  have h0 := prepend (f := run_root_1_10) ok_root_1_10_0 h1
  exact h0

theorem ok_root_1_11 : run_root_1 T4_11 suffix13972 = some suffix14035 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([0, 4608268904605170302, 0, 3683949229492383602, 0, 4607205844817349062, 17, 2819259957899906414, 0, 0, 3974044951766890454, 0, 0, 1893280894576229018, 9, 1450164515608886886, 1569215934915148498, 1784178211663921150, 1912087391141215334, 0, 9, 0, 4228887704033094186, 3964005985285924394, 4607727696104396826, 4546247480098927834, 3503807280081713762, 3450521780096649738, 17, 4418734918424287314, 3951190107815168994, 9, 4608374010865170890, 4222286893054555922, 4120799737034071362, 3635036225128504030, 4237895536000269414, 4608400630711859666, 0, 9, 9, 3871111537797310226, 9, 0, 9, 0, 9, 4545842344708020986, 9, 3644087422982189054, 3389014244939393946, 4193563012042333390, 4536844138829683434, 4294045205180644194, 0, 9, 9, 9, 0, 0, 2542750401980012938, 3155019173067758178, 4607991739227471290] ++ tail) = some tail from by
      intro tail
      rfl) suffix14035
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix49 = some suffix14035 := by
  have h12 : allH [] run_root_1 suffix14035 = some suffix14035 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_8.v).add T3_2.v).add v.v) T1_7 T2_8 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix14035 = some suffix14036 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([2183584509525340166] ++ tail) = some tail from by
      intro tail
      rfl) suffix14036
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix14036 = some suffix14036 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14036
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix14036 = some suffix14037 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix14037
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix14037 = some suffix14039 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([4608595371573821646, 3371158110333517830] ++ tail) = some tail from by
      intro tail
      rfl) suffix14039
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix14039 = some suffix14041 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([4609153400257454150, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14041
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix14041 = some suffix14043 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([3664304704706097158, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14043
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix14043 = some suffix14045 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([3610692698282922126, 3826909580768718854] ++ tail) = some tail from by
      intro tail
      rfl) suffix14045
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix14045 = some suffix14045 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14045
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix14045 = some suffix14046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14046
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix14046 = some suffix14083 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 0, 3825450780693894802, 0, 4059946064898167938, 1, 3780230135211366162, 3996737392005354754, 3870838577403270810, 4114305893619733690, 3681326676131715090, 3843685124176615090, 0, 3771152601605740314, 5, 3681256350379153410, 3461186207717791882, 0, 5, 3943124895352755834, 5, 5, 5, 3307905774079973634, 0, 4078734640062525446, 0, 3825644397542774410, 3728662391332802762, 0, 5, 5, 5, 5, 5, 3290472471299364530, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14083
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix14083 = some suffix14316 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([0, 0, 3879335740936558338, 3662714272380623082, 3698554047846947138, 3726433032417056826, 3572958784378640722, 3599857314091243938, 0, 4122847011848328466, 4474567939269333582, 4185765550992922002, 4546520065863848702, 3834115069692614530, 4068645512448841106, 3878984026014357490, 4122556843757147682, 3915777911000405746, 4186293204611503402, 21, 4249282129613034898, 3717241201158527074, 3906630034428794642, 3753155726185339066, 3960585354783758202, 0, 0, 3932824997243918426, 4185448994631063202, 21, 4005524679790958554, 3861690718288352666, 3689405737718520362, 0, 3671580751385598226, 3834027134582527890, 3716410116749138298, 3887885680784709650, 3680521988608104698, 3743326161472592258, 3599830882988333410, 3726151677800093786, 3626703015840324034, 3780063000560408770, 3717162113580406922, 3608758926062917970, 3554280332645636762, 3662608676222409154, 3868599783447116666, 0, 3761182324713069042, 3950729453214111890, 4013489679990003994, 3815075978145700370, 3662551570219801122, 3824949540478261546, 3869800904630737306, 17, 3716445240840690234, 3770198251181972170, 3645227501912856554, 0, 0, 3798754517567150082, 4006122607874152138, 21, 3645333011769071850, 3798631449616193530, 3672266725803432242, 3852604362148812874, 5, 3771627418075273426, 0, 3897587667604347042, 3582608020971984850, 3451537142730201642, 0, 5, 3654243496992184538, 3572906016309778914, 3699174017358371114, 5, 3654225990638377186, 5, 3599804477428734434, 5, 3645271464770279786, 5, 0, 3599795741339425338, 3744104529134623114, 3789017457314765298, 3644673416595774034, 3689511569454013130, 3690237160893454786, 3599866032740637274, 3442838038508476626, 3483150682985339258, 0, 4609878332635353374, 4609482464640332806, 0, 4059594384293762442, 4140509703983601186, 4501334630489674574, 3824993590040336218, 3914854536384092138, 4167540200886506938, 3906586114118391530, 4159192613833938130, 3978538232198469466, 4276198328863036754, 3888492524959963018, 3726134120015730730, 3888615773391820426, 3807031856168179866, 4005577499441370882, 3771178912273406050, 3916350463980941990, 0, 4212400249412523698, 4537249078064542762, 4293254039426045762, 3995686310437197954, 4284449150361146986, 4085441746656303410, 4401314145157256994, 4050481554177136586, 4393230440748553690, 4122416097242650690, 4501246583035139674, 3906427835840993242, 3878913605546023186, 4113532026211014538, 3950764577205000610, 4221468986564417562, 3798077433387686074, 3987483841613797282, 0, 4564947974274462598, 4492406569769637170, 4546379422013429234, 0, 4006052325046097578, 4294643649838322882, 4087073232144832258, 4429751758587172130, 5, 3979021870824429538, 4258570777558783634, 0, 4168111731408639842, 4564877476647409034, 4060086766940461114, 0, 3798587529305790418, 3997062803868358234, 3870566035656546346, 4114103703277934258, 5, 3798490815207053346, 3987844464071677714, 3654225939207821482, 3789615574552680322, 3726151660460841226, 3888598086464837602, 5, 3843535616163715042, 5, 3888985045678954330, 3798596282239424690, 3997045142702790570, 5, 5, 5, 5, 3663241908609620314, 3798613925956688002, 5, 5, 0, 4483891865631855746, 3970146879429154250, 4132223783660426794, 4294687655658001946, 5, 3997141994131429186, 4303914954597078370, 5, 0, 3942544541990525066, 4231162212015675170, 4005515866241243378, 4330215135487465362, 3825450917512091754, 4032836565611845474, 3789070182450731386, 3996587806196504658, 3851962324751489522, 4095570335229810898, 3726151711950117130, 3888492524783802418, 3933449433395501194, 3861602782272297226, 4114130039711209474, 3933616481534744946, 4222216542101706866, 3753463623456921802, 3726186818870188474, 3906638830043666658, 3789131737695525426, 4005656543432284506, 5, 3816514026821654682, 3861488536184166634, 0, 4610010332872627466, 4294309501101676194, 4493092690040468594, 4465420035698988842, 4113954186935146234, 4474884562870081146, 4159254099851745194, 4448056582021961186, 4330391022702958634, 9, 4014910076392314802, 3537528087073790050, 3618425926104127786, 0, 3681808723006724122, 0, 3852066921205733618] ++ tail) = some tail from by
      intro tail
      rfl) suffix14316
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix14316 = some suffix14326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([0, 3787535101169974050, 4103447004779126022, 0, 4526583814650616506, 3789536631239075914, 4302366730203700366, 3591659464913111602, 0, 4300943437383515090] ++ tail) = some tail from by
      intro tail
      rfl) suffix14326
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix14035 = some suffix14326 := by
  have h12 : allH [] run_root_2 suffix14326 = some suffix14326 := rfl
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

theorem ok_root_3 : run_root T3_3 suffix14326 = some suffix14372 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3424884689630650374, 3573485893461082118, 3861425913360326662, 4545295628533055494, 0, 4608120636715733954, 4608102936933254354, 0, 0, 3556499178244806290, 3344848498537205766, 3435104942867443718, 3808631531547660334, 3862656671058760094, 0, 3961603200036901870, 0, 0, 5, 3327119990481948678, 3336338089936498694, 3335841488301986550, 3299830042959287270, 2912503071537894786, 0, 3146645258066991266, 3200724093544437122, 2705354900493047490, 0, 0, 4554866361607656222, 4294264766924681222, 976381919816063394, 0, 5, 3128244492948215658, 0, 4608468867885602290, 0, 4014997720921019190, 0, 3218378616307979666, 0, 3825924624164590746, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14372
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_8.v).add T3_4.v).add v.v) T1_7 T2_8 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix14372 = some suffix14372 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14372
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix14372 = some suffix14372 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14372
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix14372 = some suffix14372 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14372
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix14372 = some suffix14373 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([4607655702030361222] ++ tail) = some tail from by
      intro tail
      rfl) suffix14373
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix14373 = some suffix14375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([4337139936358348306, 4021720620895905850] ++ tail) = some tail from by
      intro tail
      rfl) suffix14375
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix14375 = some suffix14379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([0, 3672679005598782970, 0, 3852452902127802458] ++ tail) = some tail from by
      intro tail
      rfl) suffix14379
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix14379 = some suffix14387 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([0, 3173219311485458154, 0, 5, 3137075838894217322, 5, 2542732655116425834, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14387
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix14387 = some suffix14390 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([0, 2191434265999187102, 2137197101249994454] ++ tail) = some tail from by
      intro tail
      rfl) suffix14390
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix14390 = some suffix14393 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([106778155653627902, 889946552821661694, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14393
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix14393 = some suffix14569 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([4454067086970029114, 3996243828114489350, 0, 1903169443991657442, 763389216469401598, 1614367707828854630, 1263622554095091710, 1975033351655923438, 0, 0, 0, 0, 1687436295472683242, 5, 1272410946400165046, 1776189319984193150, 1569639880164645842, 2037433578886798630, 5, 1974655102895529662, 5, 0, 2425762614140213186, 0, 2554176115594590974, 2725510469929925718, 3134845916592394238, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 3850865104904825058, 2261756241615265574, 2631590665829908478, 2838677521753522174, 3324577496842461182, 991673515408113662, 1882668694809112070, 0, 1460577242437779454, 1473026825776496638, 1703675191433068542, 0, 775, 775, 775, 775, 1167, 1167, 775, 775, 1379148166829891582, 1757168725402623998, 775, 775, 1748161500210503678, 2036171724836548606, 1784181561190481918, 775, 1167, 775, 775, 775, 1167, 1167, 1964378047831494654, 775, 1730296618311933950, 5, 775, 1712255831347437566, 2000266038793621502, 1739277480584151038, 2027287705201815550, 1865404083097128958, 2405378302150103038, 2081497906246897662, 2558439335596019710, 2009449289302278142, 2279278040864305150, 1596010347431731198, 2226038816438476798, 1803114645150597118, 2388098334675558398, 1, 2423770675003273214, 2108857913132859390, 2567833301009289214, 5, 2279647270679715838, 0, 2301345542708514206, 3062454474159919094, 0, 775, 775, 775, 775, 1167, 1167, 775, 775, 2081181307203858430, 775, 775, 17, 775, 775, 775, 775, 775, 775, 1167, 1167, 775, 775, 2054317979026337790, 775, 775, 2252273871876403198, 775, 775, 3152526749957033870, 2819322121914396670, 2927364764174340094, 17, 2486329128745025534, 2657166744024895486, 2721034089251663870, 3071989035327606782, 2856063213631541246, 3179987748670410750, 2828742445525184510, 2927777888538775550, 3188696112405745662, 2504800619215888382, 2819682865075253246, 2648563946055979006, 2909447045646864382, 3107491226883506118, 2371225891826048934, 3109270207177621502, 2659456817456750006, 3388441135578881990, 2352789486699995134, 3135755625209593854, 2784986015117484030, 0, 2757427571985584126, 2874459881468866558, 3180435971516026878, 1, 2946152643436154878, 3207114813408497662, 5, 1, 3081471851206074366, 0, 3994698910861852270, 3400223640617015930, 3860680817076985854, 3806031261908176894, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14569
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix14569 = some suffix14699 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([4057750362975257794, 0, 2532970326120209854, 0, 0, 5, 2316700976590887898, 2550958706237905530, 5, 0, 2632910991192495698, 3461080380818331090, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 4607707696878655394, 3279657958497065922, 3994700855399505118, 2442014764763717102, 2963385620543791102, 5, 3018874721283350174, 3635150404276756478, 5, 4148297522940510206, 5, 3725958000645511498, 0, 1991791587432087550, 2973522693166472190, 2307114041593593550, 2882752255764086782, 2315597331792146430, 2738513174995529726, 2549696791692918782, 2927576647229329406, 2216527203053838334, 2441663478633668526, 2450353434198552574, 2630418451785547774, 5, 2613195066407624702, 2856319455217319934, 2333972121074368510, 2738908737255460862, 2918991368457195518, 5, 2441733048355323902, 0, 4165836912441080726, 3260613415682084630, 3287635867770875822, 3377707289272774278, 3053448167465619414, 3161534223708278510, 3161534760167862158, 3233592006531813046, 2648362241548361726, 2909333147450855286, 2846397823221080062, 3017419753096679182, 2783232529381289974, 17, 2900326274114604990, 17, 3036110759253770238, 3333004891853885438, 3252178348738977790, 3508522466745364478, 3053826133202595838, 3287731555415158782, 3188872781032329214, 3386758210917281790, 2639847288579088382, 2927707923797762046, 5, 3071744225999462398, 2765613731769643006, 2990485630830964734, 2891670729627127806, 3089529822730694654, 3797404866242944462, 0, 3481291020963872446, 3499304775438626238, 3269621348625452838, 3305649789397290598, 3017420036073901934, 3341925061351649278, 3090747932752747614, 2829407457422351934, 3395721967754985270, 3706470754049859190, 3433592210921102742, 3208263296587145022, 4163007751909285634, 3995606281124691966, 3270667350700990294, 5, 0, 4608019773250180862, 4607278374887422498, 4607219572869163282, 3670441282629954758, 3296642367998938478, 3422743496632732934, 4193815913532874750, 3896024681862389758, 3904627140764069686, 4040052569937846270, 3589613554753847294, 3769714031477399550, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14699
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix14699 = some suffix14701 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14701
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix14372 = some suffix14701 := by
  have h12 : allH [] run_root_4 suffix14701 = some suffix14701 := rfl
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

theorem ok_root_5 : run_root T3_5 suffix14701 = some suffix14744 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([5, 1993451812971093030, 17, 4192858634464256478, 4608514113535139958, 1226340326547324926, 1928100612882968574, 17, 4309952070282453822, 4608443422684783454, 0, 0, 2891582335337304062, 3314656431241309718, 1, 2937563319005618174, 3571836049175965694, 0, 3841576788897017678, 0, 0, 3517389688401891326, 3517318800550211062, 3886773213351464710, 3697463193218092454, 3287635374600695198, 3481290420235062614, 3450855409597448190, 3805979764121956350, 4013137074244780030, 3553646682204258302, 3814820649390989310, 0, 3413735726039018702, 3472282890218032318, 17, 3913634863459528566, 3976685773097660310, 3562354582536441526, 3661434108960108238, 3242598640356739770, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14744
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix14744 = some suffix14753 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3904629591500900738, 0, 3242598125406062562, 0, 4608096061958521986, 3762778199006791410, 3832570388540770426, 4608034291302172906, 3459827926254766722] ++ tail) = some tail from by
      intro tail
      rfl) suffix14753
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix14753 = some suffix14760 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([3098484375329982562, 0, 0, 0, 0, 0, 3460702325761632882] ++ tail) = some tail from by
      intro tail
      rfl) suffix14760
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix14760 = some suffix14779 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 17, 0, 0, 17, 3904627889719920274, 0, 4580166468194141898, 4103076785801044406, 0, 0, 0, 4086340689816794914, 3735165124106671618, 3995770399367563754, 3397622879097604482, 1966510081389062634, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14779
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix14779 = some suffix14810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 3098483882416935030, 1175447941720482290, 3463275315200778798, 0, 3976684470170716666, 0, 3868597657633327754, 4553416308067953354, 4058636075220585426, 0, 4608595371573821646, 3798023786559201286, 0, 0, 4356238688969345386, 3871364931774066694, 4063712332496176550, 4545462170694981114, 4419993952216684522, 4609003690987550330, 3425427328838510834, 3574232668373522114, 3870667965654559082, 0, 719426718806912054, 638071611495205958, 7778890658294602, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14810
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix14810 = some suffix14823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([619924663505515510, 0, 4409028458129279826, 3798469633654966658, 4275455370095610506, 4492393412708783874, 4609196895638143798, 4609487440846444610, 3782078913262393274, 3790800419672824026, 2849912155935132162, 2399314698519579074, 2219078354515323322] ++ tail) = some tail from by
      intro tail
      rfl) suffix14823
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix14823 = some suffix14833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([7266950705441466, 1380354776138636638, 3003896826828036498, 2859781424289110394, 2093624077936535906, 1661260921724397986, 54038839083690658, 8598694977284826, 7188258406730162, 520368977631570690] ++ tail) = some tail from by
      intro tail
      rfl) suffix14833
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_8.v) T1_7 T2_8 L3 L4 L5 suffix0 = some suffix14833 := by
  have h12 : allH [] run_root suffix14833 = some suffix14833 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_08
