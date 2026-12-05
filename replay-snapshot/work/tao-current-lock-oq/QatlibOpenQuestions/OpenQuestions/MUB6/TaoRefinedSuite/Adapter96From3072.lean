module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level96From3072
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 96, indices [3072,3456)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter96From3072

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles96_3072_3456

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell3072, cell3072_ok⟩, ⟨cell3073, cell3073_ok⟩, ⟨cell3074, cell3074_ok⟩, ⟨cell3075, cell3075_ok⟩, ⟨cell3076, cell3076_ok⟩, ⟨cell3077, cell3077_ok⟩, ⟨cell3078, cell3078_ok⟩, ⟨cell3079, cell3079_ok⟩, ⟨cell3080, cell3080_ok⟩, ⟨cell3081, cell3081_ok⟩, ⟨cell3082, cell3082_ok⟩, ⟨cell3083, cell3083_ok⟩],
  #[⟨cell3084, cell3084_ok⟩, ⟨cell3085, cell3085_ok⟩, ⟨cell3086, cell3086_ok⟩, ⟨cell3087, cell3087_ok⟩, ⟨cell3088, cell3088_ok⟩, ⟨cell3089, cell3089_ok⟩, ⟨cell3090, cell3090_ok⟩, ⟨cell3091, cell3091_ok⟩, ⟨cell3092, cell3092_ok⟩, ⟨cell3093, cell3093_ok⟩, ⟨cell3094, cell3094_ok⟩, ⟨cell3095, cell3095_ok⟩],
  #[⟨cell3096, cell3096_ok⟩, ⟨cell3097, cell3097_ok⟩, ⟨cell3098, cell3098_ok⟩, ⟨cell3099, cell3099_ok⟩, ⟨cell3100, cell3100_ok⟩, ⟨cell3101, cell3101_ok⟩, ⟨cell3102, cell3102_ok⟩, ⟨cell3103, cell3103_ok⟩, ⟨cell3104, cell3104_ok⟩, ⟨cell3105, cell3105_ok⟩, ⟨cell3106, cell3106_ok⟩, ⟨cell3107, cell3107_ok⟩],
  #[⟨cell3108, cell3108_ok⟩, ⟨cell3109, cell3109_ok⟩, ⟨cell3110, cell3110_ok⟩, ⟨cell3111, cell3111_ok⟩, ⟨cell3112, cell3112_ok⟩, ⟨cell3113, cell3113_ok⟩, ⟨cell3114, cell3114_ok⟩, ⟨cell3115, cell3115_ok⟩, ⟨cell3116, cell3116_ok⟩, ⟨cell3117, cell3117_ok⟩, ⟨cell3118, cell3118_ok⟩, ⟨cell3119, cell3119_ok⟩],
  #[⟨cell3120, cell3120_ok⟩, ⟨cell3121, cell3121_ok⟩, ⟨cell3122, cell3122_ok⟩, ⟨cell3123, cell3123_ok⟩, ⟨cell3124, cell3124_ok⟩, ⟨cell3125, cell3125_ok⟩, ⟨cell3126, cell3126_ok⟩, ⟨cell3127, cell3127_ok⟩, ⟨cell3128, cell3128_ok⟩, ⟨cell3129, cell3129_ok⟩, ⟨cell3130, cell3130_ok⟩, ⟨cell3131, cell3131_ok⟩],
  #[⟨cell3132, cell3132_ok⟩, ⟨cell3133, cell3133_ok⟩, ⟨cell3134, cell3134_ok⟩, ⟨cell3135, cell3135_ok⟩, ⟨cell3136, cell3136_ok⟩, ⟨cell3137, cell3137_ok⟩, ⟨cell3138, cell3138_ok⟩, ⟨cell3139, cell3139_ok⟩, ⟨cell3140, cell3140_ok⟩, ⟨cell3141, cell3141_ok⟩, ⟨cell3142, cell3142_ok⟩, ⟨cell3143, cell3143_ok⟩],
  #[⟨cell3144, cell3144_ok⟩, ⟨cell3145, cell3145_ok⟩, ⟨cell3146, cell3146_ok⟩, ⟨cell3147, cell3147_ok⟩, ⟨cell3148, cell3148_ok⟩, ⟨cell3149, cell3149_ok⟩, ⟨cell3150, cell3150_ok⟩, ⟨cell3151, cell3151_ok⟩, ⟨cell3152, cell3152_ok⟩, ⟨cell3153, cell3153_ok⟩, ⟨cell3154, cell3154_ok⟩, ⟨cell3155, cell3155_ok⟩],
  #[⟨cell3156, cell3156_ok⟩, ⟨cell3157, cell3157_ok⟩, ⟨cell3158, cell3158_ok⟩, ⟨cell3159, cell3159_ok⟩, ⟨cell3160, cell3160_ok⟩, ⟨cell3161, cell3161_ok⟩, ⟨cell3162, cell3162_ok⟩, ⟨cell3163, cell3163_ok⟩, ⟨cell3164, cell3164_ok⟩, ⟨cell3165, cell3165_ok⟩, ⟨cell3166, cell3166_ok⟩, ⟨cell3167, cell3167_ok⟩],
  #[⟨cell3168, cell3168_ok⟩, ⟨cell3169, cell3169_ok⟩, ⟨cell3170, cell3170_ok⟩, ⟨cell3171, cell3171_ok⟩, ⟨cell3172, cell3172_ok⟩, ⟨cell3173, cell3173_ok⟩, ⟨cell3174, cell3174_ok⟩, ⟨cell3175, cell3175_ok⟩, ⟨cell3176, cell3176_ok⟩, ⟨cell3177, cell3177_ok⟩, ⟨cell3178, cell3178_ok⟩, ⟨cell3179, cell3179_ok⟩],
  #[⟨cell3180, cell3180_ok⟩, ⟨cell3181, cell3181_ok⟩, ⟨cell3182, cell3182_ok⟩, ⟨cell3183, cell3183_ok⟩, ⟨cell3184, cell3184_ok⟩, ⟨cell3185, cell3185_ok⟩, ⟨cell3186, cell3186_ok⟩, ⟨cell3187, cell3187_ok⟩, ⟨cell3188, cell3188_ok⟩, ⟨cell3189, cell3189_ok⟩, ⟨cell3190, cell3190_ok⟩, ⟨cell3191, cell3191_ok⟩],
  #[⟨cell3192, cell3192_ok⟩, ⟨cell3193, cell3193_ok⟩, ⟨cell3194, cell3194_ok⟩, ⟨cell3195, cell3195_ok⟩, ⟨cell3196, cell3196_ok⟩, ⟨cell3197, cell3197_ok⟩, ⟨cell3198, cell3198_ok⟩, ⟨cell3199, cell3199_ok⟩, ⟨cell3200, cell3200_ok⟩, ⟨cell3201, cell3201_ok⟩, ⟨cell3202, cell3202_ok⟩, ⟨cell3203, cell3203_ok⟩],
  #[⟨cell3204, cell3204_ok⟩, ⟨cell3205, cell3205_ok⟩, ⟨cell3206, cell3206_ok⟩, ⟨cell3207, cell3207_ok⟩, ⟨cell3208, cell3208_ok⟩, ⟨cell3209, cell3209_ok⟩, ⟨cell3210, cell3210_ok⟩, ⟨cell3211, cell3211_ok⟩, ⟨cell3212, cell3212_ok⟩, ⟨cell3213, cell3213_ok⟩, ⟨cell3214, cell3214_ok⟩, ⟨cell3215, cell3215_ok⟩],
  #[⟨cell3216, cell3216_ok⟩, ⟨cell3217, cell3217_ok⟩, ⟨cell3218, cell3218_ok⟩, ⟨cell3219, cell3219_ok⟩, ⟨cell3220, cell3220_ok⟩, ⟨cell3221, cell3221_ok⟩, ⟨cell3222, cell3222_ok⟩, ⟨cell3223, cell3223_ok⟩, ⟨cell3224, cell3224_ok⟩, ⟨cell3225, cell3225_ok⟩, ⟨cell3226, cell3226_ok⟩, ⟨cell3227, cell3227_ok⟩],
  #[⟨cell3228, cell3228_ok⟩, ⟨cell3229, cell3229_ok⟩, ⟨cell3230, cell3230_ok⟩, ⟨cell3231, cell3231_ok⟩, ⟨cell3232, cell3232_ok⟩, ⟨cell3233, cell3233_ok⟩, ⟨cell3234, cell3234_ok⟩, ⟨cell3235, cell3235_ok⟩, ⟨cell3236, cell3236_ok⟩, ⟨cell3237, cell3237_ok⟩, ⟨cell3238, cell3238_ok⟩, ⟨cell3239, cell3239_ok⟩],
  #[⟨cell3240, cell3240_ok⟩, ⟨cell3241, cell3241_ok⟩, ⟨cell3242, cell3242_ok⟩, ⟨cell3243, cell3243_ok⟩, ⟨cell3244, cell3244_ok⟩, ⟨cell3245, cell3245_ok⟩, ⟨cell3246, cell3246_ok⟩, ⟨cell3247, cell3247_ok⟩, ⟨cell3248, cell3248_ok⟩, ⟨cell3249, cell3249_ok⟩, ⟨cell3250, cell3250_ok⟩, ⟨cell3251, cell3251_ok⟩],
  #[⟨cell3252, cell3252_ok⟩, ⟨cell3253, cell3253_ok⟩, ⟨cell3254, cell3254_ok⟩, ⟨cell3255, cell3255_ok⟩, ⟨cell3256, cell3256_ok⟩, ⟨cell3257, cell3257_ok⟩, ⟨cell3258, cell3258_ok⟩, ⟨cell3259, cell3259_ok⟩, ⟨cell3260, cell3260_ok⟩, ⟨cell3261, cell3261_ok⟩, ⟨cell3262, cell3262_ok⟩, ⟨cell3263, cell3263_ok⟩],
  #[⟨cell3264, cell3264_ok⟩, ⟨cell3265, cell3265_ok⟩, ⟨cell3266, cell3266_ok⟩, ⟨cell3267, cell3267_ok⟩, ⟨cell3268, cell3268_ok⟩, ⟨cell3269, cell3269_ok⟩, ⟨cell3270, cell3270_ok⟩, ⟨cell3271, cell3271_ok⟩, ⟨cell3272, cell3272_ok⟩, ⟨cell3273, cell3273_ok⟩, ⟨cell3274, cell3274_ok⟩, ⟨cell3275, cell3275_ok⟩],
  #[⟨cell3276, cell3276_ok⟩, ⟨cell3277, cell3277_ok⟩, ⟨cell3278, cell3278_ok⟩, ⟨cell3279, cell3279_ok⟩, ⟨cell3280, cell3280_ok⟩, ⟨cell3281, cell3281_ok⟩, ⟨cell3282, cell3282_ok⟩, ⟨cell3283, cell3283_ok⟩, ⟨cell3284, cell3284_ok⟩, ⟨cell3285, cell3285_ok⟩, ⟨cell3286, cell3286_ok⟩, ⟨cell3287, cell3287_ok⟩],
  #[⟨cell3288, cell3288_ok⟩, ⟨cell3289, cell3289_ok⟩, ⟨cell3290, cell3290_ok⟩, ⟨cell3291, cell3291_ok⟩, ⟨cell3292, cell3292_ok⟩, ⟨cell3293, cell3293_ok⟩, ⟨cell3294, cell3294_ok⟩, ⟨cell3295, cell3295_ok⟩, ⟨cell3296, cell3296_ok⟩, ⟨cell3297, cell3297_ok⟩, ⟨cell3298, cell3298_ok⟩, ⟨cell3299, cell3299_ok⟩],
  #[⟨cell3300, cell3300_ok⟩, ⟨cell3301, cell3301_ok⟩, ⟨cell3302, cell3302_ok⟩, ⟨cell3303, cell3303_ok⟩, ⟨cell3304, cell3304_ok⟩, ⟨cell3305, cell3305_ok⟩, ⟨cell3306, cell3306_ok⟩, ⟨cell3307, cell3307_ok⟩, ⟨cell3308, cell3308_ok⟩, ⟨cell3309, cell3309_ok⟩, ⟨cell3310, cell3310_ok⟩, ⟨cell3311, cell3311_ok⟩],
  #[⟨cell3312, cell3312_ok⟩, ⟨cell3313, cell3313_ok⟩, ⟨cell3314, cell3314_ok⟩, ⟨cell3315, cell3315_ok⟩, ⟨cell3316, cell3316_ok⟩, ⟨cell3317, cell3317_ok⟩, ⟨cell3318, cell3318_ok⟩, ⟨cell3319, cell3319_ok⟩, ⟨cell3320, cell3320_ok⟩, ⟨cell3321, cell3321_ok⟩, ⟨cell3322, cell3322_ok⟩, ⟨cell3323, cell3323_ok⟩],
  #[⟨cell3324, cell3324_ok⟩, ⟨cell3325, cell3325_ok⟩, ⟨cell3326, cell3326_ok⟩, ⟨cell3327, cell3327_ok⟩, ⟨cell3328, cell3328_ok⟩, ⟨cell3329, cell3329_ok⟩, ⟨cell3330, cell3330_ok⟩, ⟨cell3331, cell3331_ok⟩, ⟨cell3332, cell3332_ok⟩, ⟨cell3333, cell3333_ok⟩, ⟨cell3334, cell3334_ok⟩, ⟨cell3335, cell3335_ok⟩],
  #[⟨cell3336, cell3336_ok⟩, ⟨cell3337, cell3337_ok⟩, ⟨cell3338, cell3338_ok⟩, ⟨cell3339, cell3339_ok⟩, ⟨cell3340, cell3340_ok⟩, ⟨cell3341, cell3341_ok⟩, ⟨cell3342, cell3342_ok⟩, ⟨cell3343, cell3343_ok⟩, ⟨cell3344, cell3344_ok⟩, ⟨cell3345, cell3345_ok⟩, ⟨cell3346, cell3346_ok⟩, ⟨cell3347, cell3347_ok⟩],
  #[⟨cell3348, cell3348_ok⟩, ⟨cell3349, cell3349_ok⟩, ⟨cell3350, cell3350_ok⟩, ⟨cell3351, cell3351_ok⟩, ⟨cell3352, cell3352_ok⟩, ⟨cell3353, cell3353_ok⟩, ⟨cell3354, cell3354_ok⟩, ⟨cell3355, cell3355_ok⟩, ⟨cell3356, cell3356_ok⟩, ⟨cell3357, cell3357_ok⟩, ⟨cell3358, cell3358_ok⟩, ⟨cell3359, cell3359_ok⟩],
  #[⟨cell3360, cell3360_ok⟩, ⟨cell3361, cell3361_ok⟩, ⟨cell3362, cell3362_ok⟩, ⟨cell3363, cell3363_ok⟩, ⟨cell3364, cell3364_ok⟩, ⟨cell3365, cell3365_ok⟩, ⟨cell3366, cell3366_ok⟩, ⟨cell3367, cell3367_ok⟩, ⟨cell3368, cell3368_ok⟩, ⟨cell3369, cell3369_ok⟩, ⟨cell3370, cell3370_ok⟩, ⟨cell3371, cell3371_ok⟩],
  #[⟨cell3372, cell3372_ok⟩, ⟨cell3373, cell3373_ok⟩, ⟨cell3374, cell3374_ok⟩, ⟨cell3375, cell3375_ok⟩, ⟨cell3376, cell3376_ok⟩, ⟨cell3377, cell3377_ok⟩, ⟨cell3378, cell3378_ok⟩, ⟨cell3379, cell3379_ok⟩, ⟨cell3380, cell3380_ok⟩, ⟨cell3381, cell3381_ok⟩, ⟨cell3382, cell3382_ok⟩, ⟨cell3383, cell3383_ok⟩],
  #[⟨cell3384, cell3384_ok⟩, ⟨cell3385, cell3385_ok⟩, ⟨cell3386, cell3386_ok⟩, ⟨cell3387, cell3387_ok⟩, ⟨cell3388, cell3388_ok⟩, ⟨cell3389, cell3389_ok⟩, ⟨cell3390, cell3390_ok⟩, ⟨cell3391, cell3391_ok⟩, ⟨cell3392, cell3392_ok⟩, ⟨cell3393, cell3393_ok⟩, ⟨cell3394, cell3394_ok⟩, ⟨cell3395, cell3395_ok⟩],
  #[⟨cell3396, cell3396_ok⟩, ⟨cell3397, cell3397_ok⟩, ⟨cell3398, cell3398_ok⟩, ⟨cell3399, cell3399_ok⟩, ⟨cell3400, cell3400_ok⟩, ⟨cell3401, cell3401_ok⟩, ⟨cell3402, cell3402_ok⟩, ⟨cell3403, cell3403_ok⟩, ⟨cell3404, cell3404_ok⟩, ⟨cell3405, cell3405_ok⟩, ⟨cell3406, cell3406_ok⟩, ⟨cell3407, cell3407_ok⟩],
  #[⟨cell3408, cell3408_ok⟩, ⟨cell3409, cell3409_ok⟩, ⟨cell3410, cell3410_ok⟩, ⟨cell3411, cell3411_ok⟩, ⟨cell3412, cell3412_ok⟩, ⟨cell3413, cell3413_ok⟩, ⟨cell3414, cell3414_ok⟩, ⟨cell3415, cell3415_ok⟩, ⟨cell3416, cell3416_ok⟩, ⟨cell3417, cell3417_ok⟩, ⟨cell3418, cell3418_ok⟩, ⟨cell3419, cell3419_ok⟩],
  #[⟨cell3420, cell3420_ok⟩, ⟨cell3421, cell3421_ok⟩, ⟨cell3422, cell3422_ok⟩, ⟨cell3423, cell3423_ok⟩, ⟨cell3424, cell3424_ok⟩, ⟨cell3425, cell3425_ok⟩, ⟨cell3426, cell3426_ok⟩, ⟨cell3427, cell3427_ok⟩, ⟨cell3428, cell3428_ok⟩, ⟨cell3429, cell3429_ok⟩, ⟨cell3430, cell3430_ok⟩, ⟨cell3431, cell3431_ok⟩],
  #[⟨cell3432, cell3432_ok⟩, ⟨cell3433, cell3433_ok⟩, ⟨cell3434, cell3434_ok⟩, ⟨cell3435, cell3435_ok⟩, ⟨cell3436, cell3436_ok⟩, ⟨cell3437, cell3437_ok⟩, ⟨cell3438, cell3438_ok⟩, ⟨cell3439, cell3439_ok⟩, ⟨cell3440, cell3440_ok⟩, ⟨cell3441, cell3441_ok⟩, ⟨cell3442, cell3442_ok⟩, ⟨cell3443, cell3443_ok⟩],
  #[⟨cell3444, cell3444_ok⟩, ⟨cell3445, cell3445_ok⟩, ⟨cell3446, cell3446_ok⟩, ⟨cell3447, cell3447_ok⟩, ⟨cell3448, cell3448_ok⟩, ⟨cell3449, cell3449_ok⟩, ⟨cell3450, cell3450_ok⟩, ⟨cell3451, cell3451_ok⟩, ⟨cell3452, cell3452_ok⟩, ⟨cell3453, cell3453_ok⟩, ⟨cell3454, cell3454_ok⟩, ⟨cell3455, cell3455_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-3072
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell3072, cell3072_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 96) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i)

private theorem ok3072 : checkRange 3072 agrees 32 = true := by decide +kernel

private theorem ok3104 : checkRange 3104 agrees 32 = true := by decide +kernel

private theorem ok3136 : checkRange 3136 agrees 32 = true := by decide +kernel

private theorem ok3168 : checkRange 3168 agrees 32 = true := by decide +kernel

private theorem ok3200 : checkRange 3200 agrees 32 = true := by decide +kernel

private theorem ok3232 : checkRange 3232 agrees 32 = true := by decide +kernel

private theorem ok3264 : checkRange 3264 agrees 32 = true := by decide +kernel

private theorem ok3296 : checkRange 3296 agrees 32 = true := by decide +kernel

private theorem ok3328 : checkRange 3328 agrees 32 = true := by decide +kernel

private theorem ok3360 : checkRange 3360 agrees 32 = true := by decide +kernel

private theorem ok3392 : checkRange 3392 agrees 32 = true := by decide +kernel

private theorem ok3424 : checkRange 3424 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 3072 agrees 384 = true :=
  (checked_append 3072 agrees 192 192
    (checked_append 3072 agrees 96 96
    (checked_append 3072 agrees 32 64
    ok3072 (checked_append 3104 agrees 32 32
    ok3104 ok3136)) (checked_append 3168 agrees 32 64
    ok3168 (checked_append 3200 agrees 32 32
    ok3200 ok3232))) (checked_append 3264 agrees 96 96
    (checked_append 3264 agrees 32 64
    ok3264 (checked_append 3296 agrees 32 32
    ok3296 ok3328)) (checked_append 3360 agrees 32 64
    ok3360 (checked_append 3392 agrees 32 32
    ok3392 ok3424))))

theorem supply (j : Nat) (hlo : 3072 ≤ j) (hhi : j < 3456) :
    ∃ c : QuadraticCell, c.level = level96.m ∧ (∀ i, c.digits i = profileDigit level96 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 3072 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 96 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter96From3072
end QatlibOpenQuestions.MUB6.TaoRefined
