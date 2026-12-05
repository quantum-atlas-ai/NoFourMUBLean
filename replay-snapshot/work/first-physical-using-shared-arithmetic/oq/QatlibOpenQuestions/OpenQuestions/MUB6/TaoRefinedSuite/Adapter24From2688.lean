module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level24From2688
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 24, indices [2688,3072)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter24From2688

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles24_2688_3072

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell2688, cell2688_ok⟩, ⟨cell2689, cell2689_ok⟩, ⟨cell2690, cell2690_ok⟩, ⟨cell2691, cell2691_ok⟩, ⟨cell2692, cell2692_ok⟩, ⟨cell2693, cell2693_ok⟩, ⟨cell2694, cell2694_ok⟩, ⟨cell2695, cell2695_ok⟩, ⟨cell2696, cell2696_ok⟩, ⟨cell2697, cell2697_ok⟩, ⟨cell2698, cell2698_ok⟩, ⟨cell2699, cell2699_ok⟩],
  #[⟨cell2700, cell2700_ok⟩, ⟨cell2701, cell2701_ok⟩, ⟨cell2702, cell2702_ok⟩, ⟨cell2703, cell2703_ok⟩, ⟨cell2704, cell2704_ok⟩, ⟨cell2705, cell2705_ok⟩, ⟨cell2706, cell2706_ok⟩, ⟨cell2707, cell2707_ok⟩, ⟨cell2708, cell2708_ok⟩, ⟨cell2709, cell2709_ok⟩, ⟨cell2710, cell2710_ok⟩, ⟨cell2711, cell2711_ok⟩],
  #[⟨cell2712, cell2712_ok⟩, ⟨cell2713, cell2713_ok⟩, ⟨cell2714, cell2714_ok⟩, ⟨cell2715, cell2715_ok⟩, ⟨cell2716, cell2716_ok⟩, ⟨cell2717, cell2717_ok⟩, ⟨cell2718, cell2718_ok⟩, ⟨cell2719, cell2719_ok⟩, ⟨cell2720, cell2720_ok⟩, ⟨cell2721, cell2721_ok⟩, ⟨cell2722, cell2722_ok⟩, ⟨cell2723, cell2723_ok⟩],
  #[⟨cell2724, cell2724_ok⟩, ⟨cell2725, cell2725_ok⟩, ⟨cell2726, cell2726_ok⟩, ⟨cell2727, cell2727_ok⟩, ⟨cell2728, cell2728_ok⟩, ⟨cell2729, cell2729_ok⟩, ⟨cell2730, cell2730_ok⟩, ⟨cell2731, cell2731_ok⟩, ⟨cell2732, cell2732_ok⟩, ⟨cell2733, cell2733_ok⟩, ⟨cell2734, cell2734_ok⟩, ⟨cell2735, cell2735_ok⟩],
  #[⟨cell2736, cell2736_ok⟩, ⟨cell2737, cell2737_ok⟩, ⟨cell2738, cell2738_ok⟩, ⟨cell2739, cell2739_ok⟩, ⟨cell2740, cell2740_ok⟩, ⟨cell2741, cell2741_ok⟩, ⟨cell2742, cell2742_ok⟩, ⟨cell2743, cell2743_ok⟩, ⟨cell2744, cell2744_ok⟩, ⟨cell2745, cell2745_ok⟩, ⟨cell2746, cell2746_ok⟩, ⟨cell2747, cell2747_ok⟩],
  #[⟨cell2748, cell2748_ok⟩, ⟨cell2749, cell2749_ok⟩, ⟨cell2750, cell2750_ok⟩, ⟨cell2751, cell2751_ok⟩, ⟨cell2752, cell2752_ok⟩, ⟨cell2753, cell2753_ok⟩, ⟨cell2754, cell2754_ok⟩, ⟨cell2755, cell2755_ok⟩, ⟨cell2756, cell2756_ok⟩, ⟨cell2757, cell2757_ok⟩, ⟨cell2758, cell2758_ok⟩, ⟨cell2759, cell2759_ok⟩],
  #[⟨cell2760, cell2760_ok⟩, ⟨cell2761, cell2761_ok⟩, ⟨cell2762, cell2762_ok⟩, ⟨cell2763, cell2763_ok⟩, ⟨cell2764, cell2764_ok⟩, ⟨cell2765, cell2765_ok⟩, ⟨cell2766, cell2766_ok⟩, ⟨cell2767, cell2767_ok⟩, ⟨cell2768, cell2768_ok⟩, ⟨cell2769, cell2769_ok⟩, ⟨cell2770, cell2770_ok⟩, ⟨cell2771, cell2771_ok⟩],
  #[⟨cell2772, cell2772_ok⟩, ⟨cell2773, cell2773_ok⟩, ⟨cell2774, cell2774_ok⟩, ⟨cell2775, cell2775_ok⟩, ⟨cell2776, cell2776_ok⟩, ⟨cell2777, cell2777_ok⟩, ⟨cell2778, cell2778_ok⟩, ⟨cell2779, cell2779_ok⟩, ⟨cell2780, cell2780_ok⟩, ⟨cell2781, cell2781_ok⟩, ⟨cell2782, cell2782_ok⟩, ⟨cell2783, cell2783_ok⟩],
  #[⟨cell2784, cell2784_ok⟩, ⟨cell2785, cell2785_ok⟩, ⟨cell2786, cell2786_ok⟩, ⟨cell2787, cell2787_ok⟩, ⟨cell2788, cell2788_ok⟩, ⟨cell2789, cell2789_ok⟩, ⟨cell2790, cell2790_ok⟩, ⟨cell2791, cell2791_ok⟩, ⟨cell2792, cell2792_ok⟩, ⟨cell2793, cell2793_ok⟩, ⟨cell2794, cell2794_ok⟩, ⟨cell2795, cell2795_ok⟩],
  #[⟨cell2796, cell2796_ok⟩, ⟨cell2797, cell2797_ok⟩, ⟨cell2798, cell2798_ok⟩, ⟨cell2799, cell2799_ok⟩, ⟨cell2800, cell2800_ok⟩, ⟨cell2801, cell2801_ok⟩, ⟨cell2802, cell2802_ok⟩, ⟨cell2803, cell2803_ok⟩, ⟨cell2804, cell2804_ok⟩, ⟨cell2805, cell2805_ok⟩, ⟨cell2806, cell2806_ok⟩, ⟨cell2807, cell2807_ok⟩],
  #[⟨cell2808, cell2808_ok⟩, ⟨cell2809, cell2809_ok⟩, ⟨cell2810, cell2810_ok⟩, ⟨cell2811, cell2811_ok⟩, ⟨cell2812, cell2812_ok⟩, ⟨cell2813, cell2813_ok⟩, ⟨cell2814, cell2814_ok⟩, ⟨cell2815, cell2815_ok⟩, ⟨cell2816, cell2816_ok⟩, ⟨cell2817, cell2817_ok⟩, ⟨cell2818, cell2818_ok⟩, ⟨cell2819, cell2819_ok⟩],
  #[⟨cell2820, cell2820_ok⟩, ⟨cell2821, cell2821_ok⟩, ⟨cell2822, cell2822_ok⟩, ⟨cell2823, cell2823_ok⟩, ⟨cell2824, cell2824_ok⟩, ⟨cell2825, cell2825_ok⟩, ⟨cell2826, cell2826_ok⟩, ⟨cell2827, cell2827_ok⟩, ⟨cell2828, cell2828_ok⟩, ⟨cell2829, cell2829_ok⟩, ⟨cell2830, cell2830_ok⟩, ⟨cell2831, cell2831_ok⟩],
  #[⟨cell2832, cell2832_ok⟩, ⟨cell2833, cell2833_ok⟩, ⟨cell2834, cell2834_ok⟩, ⟨cell2835, cell2835_ok⟩, ⟨cell2836, cell2836_ok⟩, ⟨cell2837, cell2837_ok⟩, ⟨cell2838, cell2838_ok⟩, ⟨cell2839, cell2839_ok⟩, ⟨cell2840, cell2840_ok⟩, ⟨cell2841, cell2841_ok⟩, ⟨cell2842, cell2842_ok⟩, ⟨cell2843, cell2843_ok⟩],
  #[⟨cell2844, cell2844_ok⟩, ⟨cell2845, cell2845_ok⟩, ⟨cell2846, cell2846_ok⟩, ⟨cell2847, cell2847_ok⟩, ⟨cell2848, cell2848_ok⟩, ⟨cell2849, cell2849_ok⟩, ⟨cell2850, cell2850_ok⟩, ⟨cell2851, cell2851_ok⟩, ⟨cell2852, cell2852_ok⟩, ⟨cell2853, cell2853_ok⟩, ⟨cell2854, cell2854_ok⟩, ⟨cell2855, cell2855_ok⟩],
  #[⟨cell2856, cell2856_ok⟩, ⟨cell2857, cell2857_ok⟩, ⟨cell2858, cell2858_ok⟩, ⟨cell2859, cell2859_ok⟩, ⟨cell2860, cell2860_ok⟩, ⟨cell2861, cell2861_ok⟩, ⟨cell2862, cell2862_ok⟩, ⟨cell2863, cell2863_ok⟩, ⟨cell2864, cell2864_ok⟩, ⟨cell2865, cell2865_ok⟩, ⟨cell2866, cell2866_ok⟩, ⟨cell2867, cell2867_ok⟩],
  #[⟨cell2868, cell2868_ok⟩, ⟨cell2869, cell2869_ok⟩, ⟨cell2870, cell2870_ok⟩, ⟨cell2871, cell2871_ok⟩, ⟨cell2872, cell2872_ok⟩, ⟨cell2873, cell2873_ok⟩, ⟨cell2874, cell2874_ok⟩, ⟨cell2875, cell2875_ok⟩, ⟨cell2876, cell2876_ok⟩, ⟨cell2877, cell2877_ok⟩, ⟨cell2878, cell2878_ok⟩, ⟨cell2879, cell2879_ok⟩],
  #[⟨cell2880, cell2880_ok⟩, ⟨cell2881, cell2881_ok⟩, ⟨cell2882, cell2882_ok⟩, ⟨cell2883, cell2883_ok⟩, ⟨cell2884, cell2884_ok⟩, ⟨cell2885, cell2885_ok⟩, ⟨cell2886, cell2886_ok⟩, ⟨cell2887, cell2887_ok⟩, ⟨cell2888, cell2888_ok⟩, ⟨cell2889, cell2889_ok⟩, ⟨cell2890, cell2890_ok⟩, ⟨cell2891, cell2891_ok⟩],
  #[⟨cell2892, cell2892_ok⟩, ⟨cell2893, cell2893_ok⟩, ⟨cell2894, cell2894_ok⟩, ⟨cell2895, cell2895_ok⟩, ⟨cell2896, cell2896_ok⟩, ⟨cell2897, cell2897_ok⟩, ⟨cell2898, cell2898_ok⟩, ⟨cell2899, cell2899_ok⟩, ⟨cell2900, cell2900_ok⟩, ⟨cell2901, cell2901_ok⟩, ⟨cell2902, cell2902_ok⟩, ⟨cell2903, cell2903_ok⟩],
  #[⟨cell2904, cell2904_ok⟩, ⟨cell2905, cell2905_ok⟩, ⟨cell2906, cell2906_ok⟩, ⟨cell2907, cell2907_ok⟩, ⟨cell2908, cell2908_ok⟩, ⟨cell2909, cell2909_ok⟩, ⟨cell2910, cell2910_ok⟩, ⟨cell2911, cell2911_ok⟩, ⟨cell2912, cell2912_ok⟩, ⟨cell2913, cell2913_ok⟩, ⟨cell2914, cell2914_ok⟩, ⟨cell2915, cell2915_ok⟩],
  #[⟨cell2916, cell2916_ok⟩, ⟨cell2917, cell2917_ok⟩, ⟨cell2918, cell2918_ok⟩, ⟨cell2919, cell2919_ok⟩, ⟨cell2920, cell2920_ok⟩, ⟨cell2921, cell2921_ok⟩, ⟨cell2922, cell2922_ok⟩, ⟨cell2923, cell2923_ok⟩, ⟨cell2924, cell2924_ok⟩, ⟨cell2925, cell2925_ok⟩, ⟨cell2926, cell2926_ok⟩, ⟨cell2927, cell2927_ok⟩],
  #[⟨cell2928, cell2928_ok⟩, ⟨cell2929, cell2929_ok⟩, ⟨cell2930, cell2930_ok⟩, ⟨cell2931, cell2931_ok⟩, ⟨cell2932, cell2932_ok⟩, ⟨cell2933, cell2933_ok⟩, ⟨cell2934, cell2934_ok⟩, ⟨cell2935, cell2935_ok⟩, ⟨cell2936, cell2936_ok⟩, ⟨cell2937, cell2937_ok⟩, ⟨cell2938, cell2938_ok⟩, ⟨cell2939, cell2939_ok⟩],
  #[⟨cell2940, cell2940_ok⟩, ⟨cell2941, cell2941_ok⟩, ⟨cell2942, cell2942_ok⟩, ⟨cell2943, cell2943_ok⟩, ⟨cell2944, cell2944_ok⟩, ⟨cell2945, cell2945_ok⟩, ⟨cell2946, cell2946_ok⟩, ⟨cell2947, cell2947_ok⟩, ⟨cell2948, cell2948_ok⟩, ⟨cell2949, cell2949_ok⟩, ⟨cell2950, cell2950_ok⟩, ⟨cell2951, cell2951_ok⟩],
  #[⟨cell2952, cell2952_ok⟩, ⟨cell2953, cell2953_ok⟩, ⟨cell2954, cell2954_ok⟩, ⟨cell2955, cell2955_ok⟩, ⟨cell2956, cell2956_ok⟩, ⟨cell2957, cell2957_ok⟩, ⟨cell2958, cell2958_ok⟩, ⟨cell2959, cell2959_ok⟩, ⟨cell2960, cell2960_ok⟩, ⟨cell2961, cell2961_ok⟩, ⟨cell2962, cell2962_ok⟩, ⟨cell2963, cell2963_ok⟩],
  #[⟨cell2964, cell2964_ok⟩, ⟨cell2965, cell2965_ok⟩, ⟨cell2966, cell2966_ok⟩, ⟨cell2967, cell2967_ok⟩, ⟨cell2968, cell2968_ok⟩, ⟨cell2969, cell2969_ok⟩, ⟨cell2970, cell2970_ok⟩, ⟨cell2971, cell2971_ok⟩, ⟨cell2972, cell2972_ok⟩, ⟨cell2973, cell2973_ok⟩, ⟨cell2974, cell2974_ok⟩, ⟨cell2975, cell2975_ok⟩],
  #[⟨cell2976, cell2976_ok⟩, ⟨cell2977, cell2977_ok⟩, ⟨cell2978, cell2978_ok⟩, ⟨cell2979, cell2979_ok⟩, ⟨cell2980, cell2980_ok⟩, ⟨cell2981, cell2981_ok⟩, ⟨cell2982, cell2982_ok⟩, ⟨cell2983, cell2983_ok⟩, ⟨cell2984, cell2984_ok⟩, ⟨cell2985, cell2985_ok⟩, ⟨cell2986, cell2986_ok⟩, ⟨cell2987, cell2987_ok⟩],
  #[⟨cell2988, cell2988_ok⟩, ⟨cell2989, cell2989_ok⟩, ⟨cell2990, cell2990_ok⟩, ⟨cell2991, cell2991_ok⟩, ⟨cell2992, cell2992_ok⟩, ⟨cell2993, cell2993_ok⟩, ⟨cell2994, cell2994_ok⟩, ⟨cell2995, cell2995_ok⟩, ⟨cell2996, cell2996_ok⟩, ⟨cell2997, cell2997_ok⟩, ⟨cell2998, cell2998_ok⟩, ⟨cell2999, cell2999_ok⟩],
  #[⟨cell3000, cell3000_ok⟩, ⟨cell3001, cell3001_ok⟩, ⟨cell3002, cell3002_ok⟩, ⟨cell3003, cell3003_ok⟩, ⟨cell3004, cell3004_ok⟩, ⟨cell3005, cell3005_ok⟩, ⟨cell3006, cell3006_ok⟩, ⟨cell3007, cell3007_ok⟩, ⟨cell3008, cell3008_ok⟩, ⟨cell3009, cell3009_ok⟩, ⟨cell3010, cell3010_ok⟩, ⟨cell3011, cell3011_ok⟩],
  #[⟨cell3012, cell3012_ok⟩, ⟨cell3013, cell3013_ok⟩, ⟨cell3014, cell3014_ok⟩, ⟨cell3015, cell3015_ok⟩, ⟨cell3016, cell3016_ok⟩, ⟨cell3017, cell3017_ok⟩, ⟨cell3018, cell3018_ok⟩, ⟨cell3019, cell3019_ok⟩, ⟨cell3020, cell3020_ok⟩, ⟨cell3021, cell3021_ok⟩, ⟨cell3022, cell3022_ok⟩, ⟨cell3023, cell3023_ok⟩],
  #[⟨cell3024, cell3024_ok⟩, ⟨cell3025, cell3025_ok⟩, ⟨cell3026, cell3026_ok⟩, ⟨cell3027, cell3027_ok⟩, ⟨cell3028, cell3028_ok⟩, ⟨cell3029, cell3029_ok⟩, ⟨cell3030, cell3030_ok⟩, ⟨cell3031, cell3031_ok⟩, ⟨cell3032, cell3032_ok⟩, ⟨cell3033, cell3033_ok⟩, ⟨cell3034, cell3034_ok⟩, ⟨cell3035, cell3035_ok⟩],
  #[⟨cell3036, cell3036_ok⟩, ⟨cell3037, cell3037_ok⟩, ⟨cell3038, cell3038_ok⟩, ⟨cell3039, cell3039_ok⟩, ⟨cell3040, cell3040_ok⟩, ⟨cell3041, cell3041_ok⟩, ⟨cell3042, cell3042_ok⟩, ⟨cell3043, cell3043_ok⟩, ⟨cell3044, cell3044_ok⟩, ⟨cell3045, cell3045_ok⟩, ⟨cell3046, cell3046_ok⟩, ⟨cell3047, cell3047_ok⟩],
  #[⟨cell3048, cell3048_ok⟩, ⟨cell3049, cell3049_ok⟩, ⟨cell3050, cell3050_ok⟩, ⟨cell3051, cell3051_ok⟩, ⟨cell3052, cell3052_ok⟩, ⟨cell3053, cell3053_ok⟩, ⟨cell3054, cell3054_ok⟩, ⟨cell3055, cell3055_ok⟩, ⟨cell3056, cell3056_ok⟩, ⟨cell3057, cell3057_ok⟩, ⟨cell3058, cell3058_ok⟩, ⟨cell3059, cell3059_ok⟩],
  #[⟨cell3060, cell3060_ok⟩, ⟨cell3061, cell3061_ok⟩, ⟨cell3062, cell3062_ok⟩, ⟨cell3063, cell3063_ok⟩, ⟨cell3064, cell3064_ok⟩, ⟨cell3065, cell3065_ok⟩, ⟨cell3066, cell3066_ok⟩, ⟨cell3067, cell3067_ok⟩, ⟨cell3068, cell3068_ok⟩, ⟨cell3069, cell3069_ok⟩, ⟨cell3070, cell3070_ok⟩, ⟨cell3071, cell3071_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-2688
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell2688, cell2688_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 24) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i)

private theorem ok2688 : checkRange 2688 agrees 32 = true := by decide +kernel

private theorem ok2720 : checkRange 2720 agrees 32 = true := by decide +kernel

private theorem ok2752 : checkRange 2752 agrees 32 = true := by decide +kernel

private theorem ok2784 : checkRange 2784 agrees 32 = true := by decide +kernel

private theorem ok2816 : checkRange 2816 agrees 32 = true := by decide +kernel

private theorem ok2848 : checkRange 2848 agrees 32 = true := by decide +kernel

private theorem ok2880 : checkRange 2880 agrees 32 = true := by decide +kernel

private theorem ok2912 : checkRange 2912 agrees 32 = true := by decide +kernel

private theorem ok2944 : checkRange 2944 agrees 32 = true := by decide +kernel

private theorem ok2976 : checkRange 2976 agrees 32 = true := by decide +kernel

private theorem ok3008 : checkRange 3008 agrees 32 = true := by decide +kernel

private theorem ok3040 : checkRange 3040 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 2688 agrees 384 = true :=
  (checked_append 2688 agrees 192 192
    (checked_append 2688 agrees 96 96
    (checked_append 2688 agrees 32 64
    ok2688 (checked_append 2720 agrees 32 32
    ok2720 ok2752)) (checked_append 2784 agrees 32 64
    ok2784 (checked_append 2816 agrees 32 32
    ok2816 ok2848))) (checked_append 2880 agrees 96 96
    (checked_append 2880 agrees 32 64
    ok2880 (checked_append 2912 agrees 32 32
    ok2912 ok2944)) (checked_append 2976 agrees 32 64
    ok2976 (checked_append 3008 agrees 32 32
    ok3008 ok3040))))

theorem supply (j : Nat) (hlo : 2688 ≤ j) (hhi : j < 3072) :
    ∃ c : QuadraticCell, c.level = level24.m ∧ (∀ i, c.digits i = profileDigit level24 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 2688 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 24 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter24From2688
end QatlibOpenQuestions.MUB6.TaoRefined
