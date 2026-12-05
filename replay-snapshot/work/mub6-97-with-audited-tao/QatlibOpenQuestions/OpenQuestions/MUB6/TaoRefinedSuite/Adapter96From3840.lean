module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level96From3840
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 96, indices [3840,4224)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter96From3840

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles96_3840_4224

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell3840, cell3840_ok⟩, ⟨cell3841, cell3841_ok⟩, ⟨cell3842, cell3842_ok⟩, ⟨cell3843, cell3843_ok⟩, ⟨cell3844, cell3844_ok⟩, ⟨cell3845, cell3845_ok⟩, ⟨cell3846, cell3846_ok⟩, ⟨cell3847, cell3847_ok⟩, ⟨cell3848, cell3848_ok⟩, ⟨cell3849, cell3849_ok⟩, ⟨cell3850, cell3850_ok⟩, ⟨cell3851, cell3851_ok⟩],
  #[⟨cell3852, cell3852_ok⟩, ⟨cell3853, cell3853_ok⟩, ⟨cell3854, cell3854_ok⟩, ⟨cell3855, cell3855_ok⟩, ⟨cell3856, cell3856_ok⟩, ⟨cell3857, cell3857_ok⟩, ⟨cell3858, cell3858_ok⟩, ⟨cell3859, cell3859_ok⟩, ⟨cell3860, cell3860_ok⟩, ⟨cell3861, cell3861_ok⟩, ⟨cell3862, cell3862_ok⟩, ⟨cell3863, cell3863_ok⟩],
  #[⟨cell3864, cell3864_ok⟩, ⟨cell3865, cell3865_ok⟩, ⟨cell3866, cell3866_ok⟩, ⟨cell3867, cell3867_ok⟩, ⟨cell3868, cell3868_ok⟩, ⟨cell3869, cell3869_ok⟩, ⟨cell3870, cell3870_ok⟩, ⟨cell3871, cell3871_ok⟩, ⟨cell3872, cell3872_ok⟩, ⟨cell3873, cell3873_ok⟩, ⟨cell3874, cell3874_ok⟩, ⟨cell3875, cell3875_ok⟩],
  #[⟨cell3876, cell3876_ok⟩, ⟨cell3877, cell3877_ok⟩, ⟨cell3878, cell3878_ok⟩, ⟨cell3879, cell3879_ok⟩, ⟨cell3880, cell3880_ok⟩, ⟨cell3881, cell3881_ok⟩, ⟨cell3882, cell3882_ok⟩, ⟨cell3883, cell3883_ok⟩, ⟨cell3884, cell3884_ok⟩, ⟨cell3885, cell3885_ok⟩, ⟨cell3886, cell3886_ok⟩, ⟨cell3887, cell3887_ok⟩],
  #[⟨cell3888, cell3888_ok⟩, ⟨cell3889, cell3889_ok⟩, ⟨cell3890, cell3890_ok⟩, ⟨cell3891, cell3891_ok⟩, ⟨cell3892, cell3892_ok⟩, ⟨cell3893, cell3893_ok⟩, ⟨cell3894, cell3894_ok⟩, ⟨cell3895, cell3895_ok⟩, ⟨cell3896, cell3896_ok⟩, ⟨cell3897, cell3897_ok⟩, ⟨cell3898, cell3898_ok⟩, ⟨cell3899, cell3899_ok⟩],
  #[⟨cell3900, cell3900_ok⟩, ⟨cell3901, cell3901_ok⟩, ⟨cell3902, cell3902_ok⟩, ⟨cell3903, cell3903_ok⟩, ⟨cell3904, cell3904_ok⟩, ⟨cell3905, cell3905_ok⟩, ⟨cell3906, cell3906_ok⟩, ⟨cell3907, cell3907_ok⟩, ⟨cell3908, cell3908_ok⟩, ⟨cell3909, cell3909_ok⟩, ⟨cell3910, cell3910_ok⟩, ⟨cell3911, cell3911_ok⟩],
  #[⟨cell3912, cell3912_ok⟩, ⟨cell3913, cell3913_ok⟩, ⟨cell3914, cell3914_ok⟩, ⟨cell3915, cell3915_ok⟩, ⟨cell3916, cell3916_ok⟩, ⟨cell3917, cell3917_ok⟩, ⟨cell3918, cell3918_ok⟩, ⟨cell3919, cell3919_ok⟩, ⟨cell3920, cell3920_ok⟩, ⟨cell3921, cell3921_ok⟩, ⟨cell3922, cell3922_ok⟩, ⟨cell3923, cell3923_ok⟩],
  #[⟨cell3924, cell3924_ok⟩, ⟨cell3925, cell3925_ok⟩, ⟨cell3926, cell3926_ok⟩, ⟨cell3927, cell3927_ok⟩, ⟨cell3928, cell3928_ok⟩, ⟨cell3929, cell3929_ok⟩, ⟨cell3930, cell3930_ok⟩, ⟨cell3931, cell3931_ok⟩, ⟨cell3932, cell3932_ok⟩, ⟨cell3933, cell3933_ok⟩, ⟨cell3934, cell3934_ok⟩, ⟨cell3935, cell3935_ok⟩],
  #[⟨cell3936, cell3936_ok⟩, ⟨cell3937, cell3937_ok⟩, ⟨cell3938, cell3938_ok⟩, ⟨cell3939, cell3939_ok⟩, ⟨cell3940, cell3940_ok⟩, ⟨cell3941, cell3941_ok⟩, ⟨cell3942, cell3942_ok⟩, ⟨cell3943, cell3943_ok⟩, ⟨cell3944, cell3944_ok⟩, ⟨cell3945, cell3945_ok⟩, ⟨cell3946, cell3946_ok⟩, ⟨cell3947, cell3947_ok⟩],
  #[⟨cell3948, cell3948_ok⟩, ⟨cell3949, cell3949_ok⟩, ⟨cell3950, cell3950_ok⟩, ⟨cell3951, cell3951_ok⟩, ⟨cell3952, cell3952_ok⟩, ⟨cell3953, cell3953_ok⟩, ⟨cell3954, cell3954_ok⟩, ⟨cell3955, cell3955_ok⟩, ⟨cell3956, cell3956_ok⟩, ⟨cell3957, cell3957_ok⟩, ⟨cell3958, cell3958_ok⟩, ⟨cell3959, cell3959_ok⟩],
  #[⟨cell3960, cell3960_ok⟩, ⟨cell3961, cell3961_ok⟩, ⟨cell3962, cell3962_ok⟩, ⟨cell3963, cell3963_ok⟩, ⟨cell3964, cell3964_ok⟩, ⟨cell3965, cell3965_ok⟩, ⟨cell3966, cell3966_ok⟩, ⟨cell3967, cell3967_ok⟩, ⟨cell3968, cell3968_ok⟩, ⟨cell3969, cell3969_ok⟩, ⟨cell3970, cell3970_ok⟩, ⟨cell3971, cell3971_ok⟩],
  #[⟨cell3972, cell3972_ok⟩, ⟨cell3973, cell3973_ok⟩, ⟨cell3974, cell3974_ok⟩, ⟨cell3975, cell3975_ok⟩, ⟨cell3976, cell3976_ok⟩, ⟨cell3977, cell3977_ok⟩, ⟨cell3978, cell3978_ok⟩, ⟨cell3979, cell3979_ok⟩, ⟨cell3980, cell3980_ok⟩, ⟨cell3981, cell3981_ok⟩, ⟨cell3982, cell3982_ok⟩, ⟨cell3983, cell3983_ok⟩],
  #[⟨cell3984, cell3984_ok⟩, ⟨cell3985, cell3985_ok⟩, ⟨cell3986, cell3986_ok⟩, ⟨cell3987, cell3987_ok⟩, ⟨cell3988, cell3988_ok⟩, ⟨cell3989, cell3989_ok⟩, ⟨cell3990, cell3990_ok⟩, ⟨cell3991, cell3991_ok⟩, ⟨cell3992, cell3992_ok⟩, ⟨cell3993, cell3993_ok⟩, ⟨cell3994, cell3994_ok⟩, ⟨cell3995, cell3995_ok⟩],
  #[⟨cell3996, cell3996_ok⟩, ⟨cell3997, cell3997_ok⟩, ⟨cell3998, cell3998_ok⟩, ⟨cell3999, cell3999_ok⟩, ⟨cell4000, cell4000_ok⟩, ⟨cell4001, cell4001_ok⟩, ⟨cell4002, cell4002_ok⟩, ⟨cell4003, cell4003_ok⟩, ⟨cell4004, cell4004_ok⟩, ⟨cell4005, cell4005_ok⟩, ⟨cell4006, cell4006_ok⟩, ⟨cell4007, cell4007_ok⟩],
  #[⟨cell4008, cell4008_ok⟩, ⟨cell4009, cell4009_ok⟩, ⟨cell4010, cell4010_ok⟩, ⟨cell4011, cell4011_ok⟩, ⟨cell4012, cell4012_ok⟩, ⟨cell4013, cell4013_ok⟩, ⟨cell4014, cell4014_ok⟩, ⟨cell4015, cell4015_ok⟩, ⟨cell4016, cell4016_ok⟩, ⟨cell4017, cell4017_ok⟩, ⟨cell4018, cell4018_ok⟩, ⟨cell4019, cell4019_ok⟩],
  #[⟨cell4020, cell4020_ok⟩, ⟨cell4021, cell4021_ok⟩, ⟨cell4022, cell4022_ok⟩, ⟨cell4023, cell4023_ok⟩, ⟨cell4024, cell4024_ok⟩, ⟨cell4025, cell4025_ok⟩, ⟨cell4026, cell4026_ok⟩, ⟨cell4027, cell4027_ok⟩, ⟨cell4028, cell4028_ok⟩, ⟨cell4029, cell4029_ok⟩, ⟨cell4030, cell4030_ok⟩, ⟨cell4031, cell4031_ok⟩],
  #[⟨cell4032, cell4032_ok⟩, ⟨cell4033, cell4033_ok⟩, ⟨cell4034, cell4034_ok⟩, ⟨cell4035, cell4035_ok⟩, ⟨cell4036, cell4036_ok⟩, ⟨cell4037, cell4037_ok⟩, ⟨cell4038, cell4038_ok⟩, ⟨cell4039, cell4039_ok⟩, ⟨cell4040, cell4040_ok⟩, ⟨cell4041, cell4041_ok⟩, ⟨cell4042, cell4042_ok⟩, ⟨cell4043, cell4043_ok⟩],
  #[⟨cell4044, cell4044_ok⟩, ⟨cell4045, cell4045_ok⟩, ⟨cell4046, cell4046_ok⟩, ⟨cell4047, cell4047_ok⟩, ⟨cell4048, cell4048_ok⟩, ⟨cell4049, cell4049_ok⟩, ⟨cell4050, cell4050_ok⟩, ⟨cell4051, cell4051_ok⟩, ⟨cell4052, cell4052_ok⟩, ⟨cell4053, cell4053_ok⟩, ⟨cell4054, cell4054_ok⟩, ⟨cell4055, cell4055_ok⟩],
  #[⟨cell4056, cell4056_ok⟩, ⟨cell4057, cell4057_ok⟩, ⟨cell4058, cell4058_ok⟩, ⟨cell4059, cell4059_ok⟩, ⟨cell4060, cell4060_ok⟩, ⟨cell4061, cell4061_ok⟩, ⟨cell4062, cell4062_ok⟩, ⟨cell4063, cell4063_ok⟩, ⟨cell4064, cell4064_ok⟩, ⟨cell4065, cell4065_ok⟩, ⟨cell4066, cell4066_ok⟩, ⟨cell4067, cell4067_ok⟩],
  #[⟨cell4068, cell4068_ok⟩, ⟨cell4069, cell4069_ok⟩, ⟨cell4070, cell4070_ok⟩, ⟨cell4071, cell4071_ok⟩, ⟨cell4072, cell4072_ok⟩, ⟨cell4073, cell4073_ok⟩, ⟨cell4074, cell4074_ok⟩, ⟨cell4075, cell4075_ok⟩, ⟨cell4076, cell4076_ok⟩, ⟨cell4077, cell4077_ok⟩, ⟨cell4078, cell4078_ok⟩, ⟨cell4079, cell4079_ok⟩],
  #[⟨cell4080, cell4080_ok⟩, ⟨cell4081, cell4081_ok⟩, ⟨cell4082, cell4082_ok⟩, ⟨cell4083, cell4083_ok⟩, ⟨cell4084, cell4084_ok⟩, ⟨cell4085, cell4085_ok⟩, ⟨cell4086, cell4086_ok⟩, ⟨cell4087, cell4087_ok⟩, ⟨cell4088, cell4088_ok⟩, ⟨cell4089, cell4089_ok⟩, ⟨cell4090, cell4090_ok⟩, ⟨cell4091, cell4091_ok⟩],
  #[⟨cell4092, cell4092_ok⟩, ⟨cell4093, cell4093_ok⟩, ⟨cell4094, cell4094_ok⟩, ⟨cell4095, cell4095_ok⟩, ⟨cell4096, cell4096_ok⟩, ⟨cell4097, cell4097_ok⟩, ⟨cell4098, cell4098_ok⟩, ⟨cell4099, cell4099_ok⟩, ⟨cell4100, cell4100_ok⟩, ⟨cell4101, cell4101_ok⟩, ⟨cell4102, cell4102_ok⟩, ⟨cell4103, cell4103_ok⟩],
  #[⟨cell4104, cell4104_ok⟩, ⟨cell4105, cell4105_ok⟩, ⟨cell4106, cell4106_ok⟩, ⟨cell4107, cell4107_ok⟩, ⟨cell4108, cell4108_ok⟩, ⟨cell4109, cell4109_ok⟩, ⟨cell4110, cell4110_ok⟩, ⟨cell4111, cell4111_ok⟩, ⟨cell4112, cell4112_ok⟩, ⟨cell4113, cell4113_ok⟩, ⟨cell4114, cell4114_ok⟩, ⟨cell4115, cell4115_ok⟩],
  #[⟨cell4116, cell4116_ok⟩, ⟨cell4117, cell4117_ok⟩, ⟨cell4118, cell4118_ok⟩, ⟨cell4119, cell4119_ok⟩, ⟨cell4120, cell4120_ok⟩, ⟨cell4121, cell4121_ok⟩, ⟨cell4122, cell4122_ok⟩, ⟨cell4123, cell4123_ok⟩, ⟨cell4124, cell4124_ok⟩, ⟨cell4125, cell4125_ok⟩, ⟨cell4126, cell4126_ok⟩, ⟨cell4127, cell4127_ok⟩],
  #[⟨cell4128, cell4128_ok⟩, ⟨cell4129, cell4129_ok⟩, ⟨cell4130, cell4130_ok⟩, ⟨cell4131, cell4131_ok⟩, ⟨cell4132, cell4132_ok⟩, ⟨cell4133, cell4133_ok⟩, ⟨cell4134, cell4134_ok⟩, ⟨cell4135, cell4135_ok⟩, ⟨cell4136, cell4136_ok⟩, ⟨cell4137, cell4137_ok⟩, ⟨cell4138, cell4138_ok⟩, ⟨cell4139, cell4139_ok⟩],
  #[⟨cell4140, cell4140_ok⟩, ⟨cell4141, cell4141_ok⟩, ⟨cell4142, cell4142_ok⟩, ⟨cell4143, cell4143_ok⟩, ⟨cell4144, cell4144_ok⟩, ⟨cell4145, cell4145_ok⟩, ⟨cell4146, cell4146_ok⟩, ⟨cell4147, cell4147_ok⟩, ⟨cell4148, cell4148_ok⟩, ⟨cell4149, cell4149_ok⟩, ⟨cell4150, cell4150_ok⟩, ⟨cell4151, cell4151_ok⟩],
  #[⟨cell4152, cell4152_ok⟩, ⟨cell4153, cell4153_ok⟩, ⟨cell4154, cell4154_ok⟩, ⟨cell4155, cell4155_ok⟩, ⟨cell4156, cell4156_ok⟩, ⟨cell4157, cell4157_ok⟩, ⟨cell4158, cell4158_ok⟩, ⟨cell4159, cell4159_ok⟩, ⟨cell4160, cell4160_ok⟩, ⟨cell4161, cell4161_ok⟩, ⟨cell4162, cell4162_ok⟩, ⟨cell4163, cell4163_ok⟩],
  #[⟨cell4164, cell4164_ok⟩, ⟨cell4165, cell4165_ok⟩, ⟨cell4166, cell4166_ok⟩, ⟨cell4167, cell4167_ok⟩, ⟨cell4168, cell4168_ok⟩, ⟨cell4169, cell4169_ok⟩, ⟨cell4170, cell4170_ok⟩, ⟨cell4171, cell4171_ok⟩, ⟨cell4172, cell4172_ok⟩, ⟨cell4173, cell4173_ok⟩, ⟨cell4174, cell4174_ok⟩, ⟨cell4175, cell4175_ok⟩],
  #[⟨cell4176, cell4176_ok⟩, ⟨cell4177, cell4177_ok⟩, ⟨cell4178, cell4178_ok⟩, ⟨cell4179, cell4179_ok⟩, ⟨cell4180, cell4180_ok⟩, ⟨cell4181, cell4181_ok⟩, ⟨cell4182, cell4182_ok⟩, ⟨cell4183, cell4183_ok⟩, ⟨cell4184, cell4184_ok⟩, ⟨cell4185, cell4185_ok⟩, ⟨cell4186, cell4186_ok⟩, ⟨cell4187, cell4187_ok⟩],
  #[⟨cell4188, cell4188_ok⟩, ⟨cell4189, cell4189_ok⟩, ⟨cell4190, cell4190_ok⟩, ⟨cell4191, cell4191_ok⟩, ⟨cell4192, cell4192_ok⟩, ⟨cell4193, cell4193_ok⟩, ⟨cell4194, cell4194_ok⟩, ⟨cell4195, cell4195_ok⟩, ⟨cell4196, cell4196_ok⟩, ⟨cell4197, cell4197_ok⟩, ⟨cell4198, cell4198_ok⟩, ⟨cell4199, cell4199_ok⟩],
  #[⟨cell4200, cell4200_ok⟩, ⟨cell4201, cell4201_ok⟩, ⟨cell4202, cell4202_ok⟩, ⟨cell4203, cell4203_ok⟩, ⟨cell4204, cell4204_ok⟩, ⟨cell4205, cell4205_ok⟩, ⟨cell4206, cell4206_ok⟩, ⟨cell4207, cell4207_ok⟩, ⟨cell4208, cell4208_ok⟩, ⟨cell4209, cell4209_ok⟩, ⟨cell4210, cell4210_ok⟩, ⟨cell4211, cell4211_ok⟩],
  #[⟨cell4212, cell4212_ok⟩, ⟨cell4213, cell4213_ok⟩, ⟨cell4214, cell4214_ok⟩, ⟨cell4215, cell4215_ok⟩, ⟨cell4216, cell4216_ok⟩, ⟨cell4217, cell4217_ok⟩, ⟨cell4218, cell4218_ok⟩, ⟨cell4219, cell4219_ok⟩, ⟨cell4220, cell4220_ok⟩, ⟨cell4221, cell4221_ok⟩, ⟨cell4222, cell4222_ok⟩, ⟨cell4223, cell4223_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-3840
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell3840, cell3840_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 96) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i)

private theorem ok3840 : checkRange 3840 agrees 32 = true := by decide +kernel

private theorem ok3872 : checkRange 3872 agrees 32 = true := by decide +kernel

private theorem ok3904 : checkRange 3904 agrees 32 = true := by decide +kernel

private theorem ok3936 : checkRange 3936 agrees 32 = true := by decide +kernel

private theorem ok3968 : checkRange 3968 agrees 32 = true := by decide +kernel

private theorem ok4000 : checkRange 4000 agrees 32 = true := by decide +kernel

private theorem ok4032 : checkRange 4032 agrees 32 = true := by decide +kernel

private theorem ok4064 : checkRange 4064 agrees 32 = true := by decide +kernel

private theorem ok4096 : checkRange 4096 agrees 32 = true := by decide +kernel

private theorem ok4128 : checkRange 4128 agrees 32 = true := by decide +kernel

private theorem ok4160 : checkRange 4160 agrees 32 = true := by decide +kernel

private theorem ok4192 : checkRange 4192 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 3840 agrees 384 = true :=
  (checked_append 3840 agrees 192 192
    (checked_append 3840 agrees 96 96
    (checked_append 3840 agrees 32 64
    ok3840 (checked_append 3872 agrees 32 32
    ok3872 ok3904)) (checked_append 3936 agrees 32 64
    ok3936 (checked_append 3968 agrees 32 32
    ok3968 ok4000))) (checked_append 4032 agrees 96 96
    (checked_append 4032 agrees 32 64
    ok4032 (checked_append 4064 agrees 32 32
    ok4064 ok4096)) (checked_append 4128 agrees 32 64
    ok4128 (checked_append 4160 agrees 32 32
    ok4160 ok4192))))

theorem supply (j : Nat) (hlo : 3840 ≤ j) (hhi : j < 4224) :
    ∃ c : QuadraticCell, c.level = level96.m ∧ (∀ i, c.digits i = profileDigit level96 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 3840 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 96 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter96From3840
end QatlibOpenQuestions.MUB6.TaoRefined
