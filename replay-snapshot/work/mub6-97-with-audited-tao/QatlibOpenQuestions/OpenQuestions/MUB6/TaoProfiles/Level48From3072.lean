module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles48_3072_3456

def cell3072 : QuadraticCell :=
  ⟨48, ![1, 1, 10, 30, 31], ![18, 18, 126, 366, 378], 6544985/10^8, 195332096/10^8⟩
theorem cell3072_ok : cell3072.linearCheck = true ∨ cell3072.check = true :=
  Or.inl (by decide +kernel)

def cell3073 : QuadraticCell :=
  ⟨48, ![1, 1, 10, 31, 31], ![18, 18, 126, 378, 378], 6544985/10^8, 206625318/10^8⟩
theorem cell3073_ok : cell3073.linearCheck = true ∨ cell3073.check = true :=
  Or.inl (by decide +kernel)

def cell3074 : QuadraticCell :=
  ⟨48, ![1, 1, 10, 34, 34], ![18, 18, 126, 414, 414], 6544985/10^8, 282882074/10^8⟩
theorem cell3074_ok : cell3074.linearCheck = true ∨ cell3074.check = true :=
  Or.inl (by decide +kernel)

def cell3075 : QuadraticCell :=
  ⟨48, ![1, 1, 10, 34, 35], ![18, 18, 126, 414, 426], 6544985/10^8, 295923279/10^8⟩
theorem cell3075_ok : cell3075.linearCheck = true ∨ cell3075.check = true :=
  Or.inl (by decide +kernel)

def cell3076 : QuadraticCell :=
  ⟨48, ![1, 1, 10, 35, 35], ![18, 18, 126, 426, 426], 6544985/10^8, 308967817/10^8⟩
theorem cell3076_ok : cell3076.linearCheck = true ∨ cell3076.check = true :=
  Or.inl (by decide +kernel)

def cell3077 : QuadraticCell :=
  ⟨48, ![1, 1, 11, 30, 30], ![18, 18, 138, 366, 366], 6544985/10^8, 171219164/10^8⟩
theorem cell3077_ok : cell3077.linearCheck = true ∨ cell3077.check = true :=
  Or.inl (by decide +kernel)

def cell3078 : QuadraticCell :=
  ⟨48, ![1, 1, 11, 30, 31], ![18, 18, 138, 366, 378], 6544985/10^8, 182254855/10^8⟩
theorem cell3078_ok : cell3078.linearCheck = true ∨ cell3078.check = true :=
  Or.inl (by decide +kernel)

def cell3079 : QuadraticCell :=
  ⟨48, ![1, 1, 11, 31, 31], ![18, 18, 138, 378, 378], 6544985/10^8, 193545519/10^8⟩
theorem cell3079_ok : cell3079.linearCheck = true ∨ cell3079.check = true :=
  Or.inl (by decide +kernel)

def cell3080 : QuadraticCell :=
  ⟨48, ![1, 1, 11, 32, 32], ![18, 18, 138, 390, 390], 6544985/10^8, 218047226/10^8⟩
theorem cell3080_ok : cell3080.linearCheck = true ∨ cell3080.check = true :=
  Or.inr (by decide +kernel)

def cell3081 : QuadraticCell :=
  ⟨48, ![1, 1, 11, 34, 35], ![18, 18, 138, 414, 426], 6544985/10^8, 282882074/10^8⟩
theorem cell3081_ok : cell3081.linearCheck = true ∨ cell3081.check = true :=
  Or.inl (by decide +kernel)

def cell3082 : QuadraticCell :=
  ⟨48, ![1, 1, 11, 35, 35], ![18, 18, 138, 426, 426], 6544985/10^8, 295923279/10^8⟩
theorem cell3082_ok : cell3082.linearCheck = true ∨ cell3082.check = true :=
  Or.inl (by decide +kernel)

def cell3083 : QuadraticCell :=
  ⟨48, ![1, 1, 12, 32, 32], ![18, 18, 150, 390, 390], 6544985/10^8, 205209450/10^8⟩
theorem cell3083_ok : cell3083.linearCheck = true ∨ cell3083.check = true :=
  Or.inl (by decide +kernel)

def cell3084 : QuadraticCell :=
  ⟨48, ![1, 1, 12, 32, 33], ![18, 18, 150, 390, 402], 6544985/10^8, 218060025/10^8⟩
theorem cell3084_ok : cell3084.linearCheck = true ∨ cell3084.check = true :=
  Or.inr (by decide +kernel)

def cell3085 : QuadraticCell :=
  ⟨48, ![1, 1, 12, 35, 35], ![18, 18, 150, 426, 426], 6544985/10^8, 283134161/10^8⟩
theorem cell3085_ok : cell3085.linearCheck = true ∨ cell3085.check = true :=
  Or.inl (by decide +kernel)

def cell3086 : QuadraticCell :=
  ⟨48, ![1, 1, 13, 32, 32], ![18, 18, 162, 390, 390], 6544985/10^8, 192880817/10^8⟩
theorem cell3086_ok : cell3086.linearCheck = true ∨ cell3086.check = true :=
  Or.inl (by decide +kernel)

def cell3087 : QuadraticCell :=
  ⟨48, ![1, 1, 13, 32, 33], ![18, 18, 162, 390, 402], 6544985/10^8, 205781211/10^8⟩
theorem cell3087_ok : cell3087.linearCheck = true ∨ cell3087.check = true :=
  Or.inl (by decide +kernel)

def cell3088 : QuadraticCell :=
  ⟨48, ![1, 1, 14, 14, 37], ![18, 18, 174, 174, 450], 6544985/10^8, 283153225/10^8⟩
theorem cell3088_ok : cell3088.linearCheck = true ∨ cell3088.check = true :=
  Or.inl (by decide +kernel)

def cell3089 : QuadraticCell :=
  ⟨48, ![1, 1, 14, 14, 38], ![18, 18, 174, 174, 462], 6544985/10^8, 295941842/10^8⟩
theorem cell3089_ok : cell3089.linearCheck = true ∨ cell3089.check = true :=
  Or.inl (by decide +kernel)

def cell3090 : QuadraticCell :=
  ⟨48, ![1, 1, 14, 14, 39], ![18, 18, 174, 174, 474], 6544985/10^8, 308986210/10^8⟩
theorem cell3090_ok : cell3090.linearCheck = true ∨ cell3090.check = true :=
  Or.inl (by decide +kernel)

def cell3091 : QuadraticCell :=
  ⟨48, ![1, 1, 14, 15, 38], ![18, 18, 174, 186, 462], 6544985/10^8, 282900823/10^8⟩
theorem cell3091_ok : cell3091.linearCheck = true ∨ cell3091.check = true :=
  Or.inl (by decide +kernel)

def cell3092 : QuadraticCell :=
  ⟨48, ![1, 1, 14, 15, 39], ![18, 18, 174, 186, 474], 6544985/10^8, 295941842/10^8⟩
theorem cell3092_ok : cell3092.linearCheck = true ∨ cell3092.check = true :=
  Or.inl (by decide +kernel)

def cell3093 : QuadraticCell :=
  ⟨48, ![1, 1, 15, 15, 39], ![18, 18, 186, 186, 474], 6544985/10^8, 282900823/10^8⟩
theorem cell3093_ok : cell3093.linearCheck = true ∨ cell3093.check = true :=
  Or.inl (by decide +kernel)

def cell3094 : QuadraticCell :=
  ⟨48, ![1, 1, 16, 16, 41], ![18, 18, 198, 198, 498], 6544985/10^8, 282706649/10^8⟩
theorem cell3094_ok : cell3094.linearCheck = true ∨ cell3094.check = true :=
  Or.inl (by decide +kernel)

def cell3095 : QuadraticCell :=
  ⟨48, ![1, 1, 16, 16, 42], ![18, 18, 198, 198, 510], 6544985/10^8, 295201876/10^8⟩
theorem cell3095_ok : cell3095.linearCheck = true ∨ cell3095.check = true :=
  Or.inl (by decide +kernel)

def cell3096 : QuadraticCell :=
  ⟨48, ![1, 1, 16, 16, 43], ![18, 18, 198, 198, 522], 6544985/10^8, 307168374/10^8⟩
theorem cell3096_ok : cell3096.linearCheck = true ∨ cell3096.check = true :=
  Or.inl (by decide +kernel)

def cell3097 : QuadraticCell :=
  ⟨48, ![1, 1, 16, 16, 44], ![18, 18, 198, 198, 534], 6544985/10^8, 318472134/10^8⟩
theorem cell3097_ok : cell3097.linearCheck = true ∨ cell3097.check = true :=
  Or.inl (by decide +kernel)

def cell3098 : QuadraticCell :=
  ⟨48, ![1, 1, 16, 16, 45], ![18, 18, 198, 198, 546], 6544985/10^8, 328997588/10^8⟩
theorem cell3098_ok : cell3098.linearCheck = true ∨ cell3098.check = true :=
  Or.inl (by decide +kernel)

def cell3099 : QuadraticCell :=
  ⟨48, ![1, 1, 16, 17, 42], ![18, 18, 198, 210, 510], 6544985/10^8, 282302125/10^8⟩
theorem cell3099_ok : cell3099.linearCheck = true ∨ cell3099.check = true :=
  Or.inl (by decide +kernel)

def cell3100 : QuadraticCell :=
  ⟨48, ![1, 1, 16, 17, 43], ![18, 18, 198, 210, 522], 6544985/10^8, 294231553/10^8⟩
theorem cell3100_ok : cell3100.linearCheck = true ∨ cell3100.check = true :=
  Or.inl (by decide +kernel)

def cell3101 : QuadraticCell :=
  ⟨48, ![1, 1, 16, 17, 44], ![18, 18, 198, 210, 534], 6544985/10^8, 305496546/10^8⟩
theorem cell3101_ok : cell3101.linearCheck = true ∨ cell3101.check = true :=
  Or.inl (by decide +kernel)

def cell3102 : QuadraticCell :=
  ⟨48, ![1, 1, 16, 17, 45], ![18, 18, 198, 210, 546], 6544985/10^8, 315985275/10^8⟩
theorem cell3102_ok : cell3102.linearCheck = true ∨ cell3102.check = true :=
  Or.inl (by decide +kernel)

def cell3103 : QuadraticCell :=
  ⟨48, ![1, 1, 17, 17, 38], ![18, 18, 210, 210, 462], 6544985/10^8, 218064748/10^8⟩
theorem cell3103_ok : cell3103.linearCheck = true ∨ cell3103.check = true :=
  Or.inr (by decide +kernel)

def cell3104 : QuadraticCell :=
  ⟨48, ![1, 1, 17, 17, 43], ![18, 18, 210, 210, 522], 6544985/10^8, 281308032/10^8⟩
theorem cell3104_ok : cell3104.linearCheck = true ∨ cell3104.check = true :=
  Or.inl (by decide +kernel)

def cell3105 : QuadraticCell :=
  ⟨48, ![1, 1, 17, 17, 44], ![18, 18, 210, 210, 534], 6544985/10^8, 292530315/10^8⟩
theorem cell3105_ok : cell3105.linearCheck = true ∨ cell3105.check = true :=
  Or.inl (by decide +kernel)

def cell3106 : QuadraticCell :=
  ⟨48, ![1, 1, 17, 17, 45], ![18, 18, 210, 210, 546], 6544985/10^8, 302978846/10^8⟩
theorem cell3106_ok : cell3106.linearCheck = true ∨ cell3106.check = true :=
  Or.inl (by decide +kernel)

def cell3107 : QuadraticCell :=
  ⟨48, ![1, 1, 18, 18, 40], ![18, 18, 222, 222, 486], 6544985/10^8, 219632906/10^8⟩
theorem cell3107_ok : cell3107.linearCheck = true ∨ cell3107.check = true :=
  Or.inr (by decide +kernel)

def cell3108 : QuadraticCell :=
  ⟨48, ![1, 1, 18, 19, 40], ![18, 18, 222, 234, 486], 6544985/10^8, 208283524/10^8⟩
theorem cell3108_ok : cell3108.linearCheck = true ∨ cell3108.check = true :=
  Or.inl (by decide +kernel)

def cell3109 : QuadraticCell :=
  ⟨48, ![1, 1, 18, 19, 41], ![18, 18, 222, 234, 498], 6544985/10^8, 220904718/10^8⟩
theorem cell3109_ok : cell3109.linearCheck = true ∨ cell3109.check = true :=
  Or.inr (by decide +kernel)

def cell3110 : QuadraticCell :=
  ⟨48, ![1, 1, 19, 19, 40], ![18, 18, 234, 234, 486], 6544985/10^8, 197148789/10^8⟩
theorem cell3110_ok : cell3110.linearCheck = true ∨ cell3110.check = true :=
  Or.inl (by decide +kernel)

def cell3111 : QuadraticCell :=
  ⟨48, ![1, 1, 19, 19, 41], ![18, 18, 234, 234, 498], 6544985/10^8, 209652016/10^8⟩
theorem cell3111_ok : cell3111.linearCheck = true ∨ cell3111.check = true :=
  Or.inl (by decide +kernel)

def cell3112 : QuadraticCell :=
  ⟨48, ![1, 1, 19, 19, 42], ![18, 18, 234, 234, 510], 6544985/10^8, 221660875/10^8⟩
theorem cell3112_ok : cell3112.linearCheck = true ∨ cell3112.check = true :=
  Or.inr (by decide +kernel)

def cell3113 : QuadraticCell :=
  ⟨48, ![1, 2, 4, 20, 20], ![18, 30, 54, 246, 246], 6544985/10^8, 277336241/10^8⟩
theorem cell3113_ok : cell3113.linearCheck = true ∨ cell3113.check = true :=
  Or.inr (by decide +kernel)

def cell3114 : QuadraticCell :=
  ⟨48, ![1, 2, 4, 30, 33], ![18, 30, 54, 366, 402], 6544985/10^8, 284819597/10^8⟩
theorem cell3114_ok : cell3114.linearCheck = true ∨ cell3114.check = true :=
  Or.inl (by decide +kernel)

def cell3115 : QuadraticCell :=
  ⟨48, ![1, 2, 4, 31, 32], ![18, 30, 54, 378, 390], 6544985/10^8, 283823464/10^8⟩
theorem cell3115_ok : cell3115.linearCheck = true ∨ cell3115.check = true :=
  Or.inl (by decide +kernel)

def cell3116 : QuadraticCell :=
  ⟨48, ![1, 2, 4, 31, 33], ![18, 30, 54, 378, 402], 6544985/10^8, 296745580/10^8⟩
theorem cell3116_ok : cell3116.linearCheck = true ∨ cell3116.check = true :=
  Or.inl (by decide +kernel)

def cell3117 : QuadraticCell :=
  ⟨48, ![1, 2, 4, 32, 32], ![18, 30, 54, 390, 390], 6544985/10^8, 296380520/10^8⟩
theorem cell3117_ok : cell3117.linearCheck = true ∨ cell3117.check = true :=
  Or.inl (by decide +kernel)

def cell3118 : QuadraticCell :=
  ⟨48, ![1, 2, 4, 32, 33], ![18, 30, 54, 390, 402], 6544985/10^8, 309326480/10^8⟩
theorem cell3118_ok : cell3118.linearCheck = true ∨ cell3118.check = true :=
  Or.inl (by decide +kernel)

def cell3119 : QuadraticCell :=
  ⟨48, ![1, 2, 4, 33, 33], ![18, 30, 54, 402, 402], 6544985/10^8, 322283315/10^8⟩
theorem cell3119_ok : cell3119.linearCheck = true ∨ cell3119.check = true :=
  Or.inl (by decide +kernel)

def cell3120 : QuadraticCell :=
  ⟨48, ![1, 2, 5, 20, 20], ![18, 30, 66, 246, 246], 6544985/10^8, 279316038/10^8⟩
theorem cell3120_ok : cell3120.linearCheck = true ∨ cell3120.check = true :=
  Or.inl (by decide +kernel)

def cell3121 : QuadraticCell :=
  ⟨48, ![1, 2, 5, 30, 33], ![18, 30, 66, 366, 402], 6544985/10^8, 274895937/10^8⟩
theorem cell3121_ok : cell3121.linearCheck = true ∨ cell3121.check = true :=
  Or.inr (by decide +kernel)

def cell3122 : QuadraticCell :=
  ⟨48, ![1, 2, 5, 31, 32], ![18, 30, 66, 378, 390], 6544985/10^8, 273801289/10^8⟩
theorem cell3122_ok : cell3122.linearCheck = true ∨ cell3122.check = true :=
  Or.inr (by decide +kernel)

def cell3123 : QuadraticCell :=
  ⟨48, ![1, 2, 5, 31, 33], ![18, 30, 66, 378, 402], 6544985/10^8, 286658276/10^8⟩
theorem cell3123_ok : cell3123.linearCheck = true ∨ cell3123.check = true :=
  Or.inl (by decide +kernel)

def cell3124 : QuadraticCell :=
  ⟨48, ![1, 2, 5, 32, 32], ![18, 30, 66, 390, 390], 6544985/10^8, 286245774/10^8⟩
theorem cell3124_ok : cell3124.linearCheck = true ∨ cell3124.check = true :=
  Or.inl (by decide +kernel)

def cell3125 : QuadraticCell :=
  ⟨48, ![1, 2, 5, 32, 33], ![18, 30, 66, 390, 402], 6544985/10^8, 299134991/10^8⟩
theorem cell3125_ok : cell3125.linearCheck = true ∨ cell3125.check = true :=
  Or.inl (by decide +kernel)

def cell3126 : QuadraticCell :=
  ⟨48, ![1, 2, 5, 33, 33], ![18, 30, 66, 402, 402], 6544985/10^8, 312040139/10^8⟩
theorem cell3126_ok : cell3126.linearCheck = true ∨ cell3126.check = true :=
  Or.inl (by decide +kernel)

def cell3127 : QuadraticCell :=
  ⟨48, ![1, 2, 6, 22, 23], ![18, 30, 78, 270, 282], 6544985/10^8, 221910513/10^8⟩
theorem cell3127_ok : cell3127.linearCheck = true ∨ cell3127.check = true :=
  Or.inr (by decide +kernel)

def cell3128 : QuadraticCell :=
  ⟨48, ![1, 2, 6, 23, 23], ![18, 30, 78, 282, 282], 6544985/10^8, 211897779/10^8⟩
theorem cell3128_ok : cell3128.linearCheck = true ∨ cell3128.check = true :=
  Or.inl (by decide +kernel)

def cell3129 : QuadraticCell :=
  ⟨48, ![1, 2, 6, 28, 30], ![18, 30, 78, 342, 366], 6544985/10^8, 209660932/10^8⟩
theorem cell3129_ok : cell3129.linearCheck = true ∨ cell3129.check = true :=
  Or.inl (by decide +kernel)

def cell3130 : QuadraticCell :=
  ⟨48, ![1, 2, 6, 28, 31], ![18, 30, 78, 342, 378], 6544985/10^8, 220321964/10^8⟩
theorem cell3130_ok : cell3130.linearCheck = true ∨ cell3130.check = true :=
  Or.inr (by decide +kernel)

def cell3131 : QuadraticCell :=
  ⟨48, ![1, 2, 6, 29, 30], ![18, 30, 78, 354, 366], 6544985/10^8, 218055751/10^8⟩
theorem cell3131_ok : cell3131.linearCheck = true ∨ cell3131.check = true :=
  Or.inr (by decide +kernel)

def cell3132 : QuadraticCell :=
  ⟨48, ![1, 2, 6, 31, 33], ![18, 30, 78, 378, 402], 6544985/10^8, 275762762/10^8⟩
theorem cell3132_ok : cell3132.linearCheck = true ∨ cell3132.check = true :=
  Or.inr (by decide +kernel)

def cell3133 : QuadraticCell :=
  ⟨48, ![1, 2, 6, 32, 32], ![18, 30, 78, 390, 390], 6544985/10^8, 275307806/10^8⟩
theorem cell3133_ok : cell3133.linearCheck = true ∨ cell3133.check = true :=
  Or.inr (by decide +kernel)

def cell3134 : QuadraticCell :=
  ⟨48, ![1, 2, 6, 32, 33], ![18, 30, 78, 390, 402], 6544985/10^8, 288137695/10^8⟩
theorem cell3134_ok : cell3134.linearCheck = true ∨ cell3134.check = true :=
  Or.inl (by decide +kernel)

def cell3135 : QuadraticCell :=
  ⟨48, ![1, 2, 6, 33, 33], ![18, 30, 78, 402, 402], 6544985/10^8, 300989168/10^8⟩
theorem cell3135_ok : cell3135.linearCheck = true ∨ cell3135.check = true :=
  Or.inl (by decide +kernel)

def cell3136 : QuadraticCell :=
  ⟨48, ![1, 2, 7, 22, 23], ![18, 30, 90, 270, 282], 6544985/10^8, 220254288/10^8⟩
theorem cell3136_ok : cell3136.linearCheck = true ∨ cell3136.check = true :=
  Or.inr (by decide +kernel)

def cell3137 : QuadraticCell :=
  ⟨48, ![1, 2, 7, 23, 23], ![18, 30, 90, 282, 282], 6544985/10^8, 209755194/10^8⟩
theorem cell3137_ok : cell3137.linearCheck = true ∨ cell3137.check = true :=
  Or.inl (by decide +kernel)

def cell3138 : QuadraticCell :=
  ⟨48, ![1, 2, 7, 28, 30], ![18, 30, 90, 342, 366], 6544985/10^8, 199288360/10^8⟩
theorem cell3138_ok : cell3138.linearCheck = true ∨ cell3138.check = true :=
  Or.inl (by decide +kernel)

def cell3139 : QuadraticCell :=
  ⟨48, ![1, 2, 7, 28, 31], ![18, 30, 90, 342, 378], 6544985/10^8, 209660932/10^8⟩
theorem cell3139_ok : cell3139.linearCheck = true ∨ cell3139.check = true :=
  Or.inl (by decide +kernel)

def cell3140 : QuadraticCell :=
  ⟨48, ![1, 2, 7, 29, 30], ![18, 30, 90, 354, 366], 6544985/10^8, 207306319/10^8⟩
theorem cell3140_ok : cell3140.linearCheck = true ∨ cell3140.check = true :=
  Or.inl (by decide +kernel)

def cell3141 : QuadraticCell :=
  ⟨48, ![1, 2, 7, 29, 31], ![18, 30, 90, 354, 378], 6544985/10^8, 218055751/10^8⟩
theorem cell3141_ok : cell3141.linearCheck = true ∨ cell3141.check = true :=
  Or.inr (by decide +kernel)

def cell3142 : QuadraticCell :=
  ⟨48, ![1, 2, 7, 30, 30], ![18, 30, 90, 366, 366], 6544985/10^8, 217018514/10^8⟩
theorem cell3142_ok : cell3142.linearCheck = true ∨ cell3142.check = true :=
  Or.inr (by decide +kernel)

def cell3143 : QuadraticCell :=
  ⟨48, ![1, 2, 7, 32, 33], ![18, 30, 90, 390, 402], 6544985/10^8, 276438311/10^8⟩
theorem cell3143_ok : cell3143.linearCheck = true ∨ cell3143.check = true :=
  Or.inr (by decide +kernel)

def cell3144 : QuadraticCell :=
  ⟨48, ![1, 2, 7, 33, 33], ![18, 30, 90, 402, 402], 6544985/10^8, 289238212/10^8⟩
theorem cell3144_ok : cell3144.linearCheck = true ∨ cell3144.check = true :=
  Or.inl (by decide +kernel)

def cell3145 : QuadraticCell :=
  ⟨48, ![1, 2, 8, 30, 30], ![18, 30, 102, 366, 366], 6544985/10^8, 205329803/10^8⟩
theorem cell3145_ok : cell3145.linearCheck = true ∨ cell3145.check = true :=
  Or.inl (by decide +kernel)

def cell3146 : QuadraticCell :=
  ⟨48, ![1, 2, 8, 30, 31], ![18, 30, 102, 366, 378], 6544985/10^8, 216177540/10^8⟩
theorem cell3146_ok : cell3146.linearCheck = true ∨ cell3146.check = true :=
  Or.inr (by decide +kernel)

def cell3147 : QuadraticCell :=
  ⟨48, ![1, 2, 8, 32, 34], ![18, 30, 102, 390, 414], 6544985/10^8, 277178157/10^8⟩
theorem cell3147_ok : cell3147.linearCheck = true ∨ cell3147.check = true :=
  Or.inr (by decide +kernel)

def cell3148 : QuadraticCell :=
  ⟨48, ![1, 2, 8, 32, 35], ![18, 30, 102, 390, 426], 6544985/10^8, 290250053/10^8⟩
theorem cell3148_ok : cell3148.linearCheck = true ∨ cell3148.check = true :=
  Or.inl (by decide +kernel)

def cell3149 : QuadraticCell :=
  ⟨48, ![1, 2, 8, 33, 33], ![18, 30, 102, 402, 402], 6544985/10^8, 276912464/10^8⟩
theorem cell3149_ok : cell3149.linearCheck = true ∨ cell3149.check = true :=
  Or.inr (by decide +kernel)

def cell3150 : QuadraticCell :=
  ⟨48, ![1, 2, 8, 33, 34], ![18, 30, 102, 402, 414], 6544985/10^8, 289945398/10^8⟩
theorem cell3150_ok : cell3150.linearCheck = true ∨ cell3150.check = true :=
  Or.inl (by decide +kernel)

def cell3151 : QuadraticCell :=
  ⟨48, ![1, 2, 8, 33, 35], ![18, 30, 102, 402, 426], 6544985/10^8, 303011950/10^8⟩
theorem cell3151_ok : cell3151.linearCheck = true ∨ cell3151.check = true :=
  Or.inl (by decide +kernel)

def cell3152 : QuadraticCell :=
  ⟨48, ![1, 2, 9, 30, 30], ![18, 30, 114, 366, 366], 6544985/10^8, 193088217/10^8⟩
theorem cell3152_ok : cell3152.linearCheck = true ∨ cell3152.check = true :=
  Or.inl (by decide +kernel)

def cell3153 : QuadraticCell :=
  ⟨48, ![1, 2, 9, 30, 31], ![18, 30, 114, 366, 378], 6544985/10^8, 203776631/10^8⟩
theorem cell3153_ok : cell3153.linearCheck = true ∨ cell3153.check = true :=
  Or.inl (by decide +kernel)

def cell3154 : QuadraticCell :=
  ⟨48, ![1, 2, 9, 30, 32], ![18, 30, 114, 366, 390], 6544985/10^8, 215549584/10^8⟩
theorem cell3154_ok : cell3154.linearCheck = true ∨ cell3154.check = true :=
  Or.inr (by decide +kernel)

def cell3155 : QuadraticCell :=
  ⟨48, ![1, 2, 9, 31, 31], ![18, 30, 114, 378, 378], 6544985/10^8, 214730009/10^8⟩
theorem cell3155_ok : cell3155.linearCheck = true ∨ cell3155.check = true :=
  Or.inr (by decide +kernel)

def cell3156 : QuadraticCell :=
  ⟨48, ![1, 2, 9, 32, 35], ![18, 30, 114, 390, 426], 6544985/10^8, 277517838/10^8⟩
theorem cell3156_ok : cell3156.linearCheck = true ∨ cell3156.check = true :=
  Or.inr (by decide +kernel)

def cell3157 : QuadraticCell :=
  ⟨48, ![1, 2, 9, 33, 34], ![18, 30, 114, 402, 414], 6544985/10^8, 277178157/10^8⟩
theorem cell3157_ok : cell3157.linearCheck = true ∨ cell3157.check = true :=
  Or.inr (by decide +kernel)

def cell3158 : QuadraticCell :=
  ⟨48, ![1, 2, 9, 33, 35], ![18, 30, 114, 402, 426], 6544985/10^8, 290250053/10^8⟩
theorem cell3158_ok : cell3158.linearCheck = true ∨ cell3158.check = true :=
  Or.inl (by decide +kernel)

def cell3159 : QuadraticCell :=
  ⟨48, ![1, 2, 10, 33, 35], ![18, 30, 126, 402, 426], 6544985/10^8, 277231442/10^8⟩
theorem cell3159_ok : cell3159.linearCheck = true ∨ cell3159.check = true :=
  Or.inr (by decide +kernel)

def cell3160 : QuadraticCell :=
  ⟨48, ![1, 2, 10, 34, 36], ![18, 30, 126, 414, 438], 6544985/10^8, 303157325/10^8⟩
theorem cell3160_ok : cell3160.linearCheck = true ∨ cell3160.check = true :=
  Or.inl (by decide +kernel)

def cell3161 : QuadraticCell :=
  ⟨48, ![1, 2, 10, 34, 37], ![18, 30, 126, 414, 450], 6544985/10^8, 315712667/10^8⟩
theorem cell3161_ok : cell3161.linearCheck = true ∨ cell3161.check = true :=
  Or.inl (by decide +kernel)

def cell3162 : QuadraticCell :=
  ⟨48, ![1, 2, 10, 35, 36], ![18, 30, 126, 426, 438], 6544985/10^8, 316232841/10^8⟩
theorem cell3162_ok : cell3162.linearCheck = true ∨ cell3162.check = true :=
  Or.inl (by decide +kernel)

def cell3163 : QuadraticCell :=
  ⟨48, ![1, 2, 10, 35, 37], ![18, 30, 126, 426, 450], 6544985/10^8, 328791544/10^8⟩
theorem cell3163_ok : cell3163.linearCheck = true ∨ cell3163.check = true :=
  Or.inl (by decide +kernel)

def cell3164 : QuadraticCell :=
  ⟨48, ![1, 2, 11, 34, 36], ![18, 30, 138, 414, 438], 6544985/10^8, 290082269/10^8⟩
theorem cell3164_ok : cell3164.linearCheck = true ∨ cell3164.check = true :=
  Or.inl (by decide +kernel)

def cell3165 : QuadraticCell :=
  ⟨48, ![1, 2, 11, 34, 37], ![18, 30, 138, 414, 450], 6544985/10^8, 302633941/10^8⟩
theorem cell3165_ok : cell3165.linearCheck = true ∨ cell3165.check = true :=
  Or.inl (by decide +kernel)

def cell3166 : QuadraticCell :=
  ⟨48, ![1, 2, 11, 35, 36], ![18, 30, 138, 426, 438], 6544985/10^8, 303157325/10^8⟩
theorem cell3166_ok : cell3166.linearCheck = true ∨ cell3166.check = true :=
  Or.inl (by decide +kernel)

def cell3167 : QuadraticCell :=
  ⟨48, ![1, 2, 11, 35, 37], ![18, 30, 138, 426, 450], 6544985/10^8, 315712667/10^8⟩
theorem cell3167_ok : cell3167.linearCheck = true ∨ cell3167.check = true :=
  Or.inl (by decide +kernel)

def cell3168 : QuadraticCell :=
  ⟨48, ![1, 2, 12, 34, 36], ![18, 30, 150, 414, 438], 6544985/10^8, 277178157/10^8⟩
theorem cell3168_ok : cell3168.linearCheck = true ∨ cell3168.check = true :=
  Or.inr (by decide +kernel)

def cell3169 : QuadraticCell :=
  ⟨48, ![1, 2, 12, 34, 37], ![18, 30, 150, 414, 450], 6544985/10^8, 289703352/10^8⟩
theorem cell3169_ok : cell3169.linearCheck = true ∨ cell3169.check = true :=
  Or.inl (by decide +kernel)

def cell3170 : QuadraticCell :=
  ⟨48, ![1, 2, 12, 35, 36], ![18, 30, 150, 426, 438], 6544985/10^8, 290250053/10^8⟩
theorem cell3170_ok : cell3170.linearCheck = true ∨ cell3170.check = true :=
  Or.inl (by decide +kernel)

def cell3171 : QuadraticCell :=
  ⟨48, ![1, 2, 12, 35, 37], ![18, 30, 150, 426, 450], 6544985/10^8, 302780350/10^8⟩
theorem cell3171_ok : cell3171.linearCheck = true ∨ cell3171.check = true :=
  Or.inl (by decide +kernel)

def cell3172 : QuadraticCell :=
  ⟨48, ![1, 2, 12, 36, 36], ![18, 30, 150, 438, 438], 6544985/10^8, 303157325/10^8⟩
theorem cell3172_ok : cell3172.linearCheck = true ∨ cell3172.check = true :=
  Or.inl (by decide +kernel)

def cell3173 : QuadraticCell :=
  ⟨48, ![1, 2, 12, 36, 37], ![18, 30, 150, 438, 450], 6544985/10^8, 315712667/10^8⟩
theorem cell3173_ok : cell3173.linearCheck = true ∨ cell3173.check = true :=
  Or.inl (by decide +kernel)

def cell3174 : QuadraticCell :=
  ⟨48, ![1, 2, 12, 37, 37], ![18, 30, 150, 450, 450], 6544985/10^8, 328309029/10^8⟩
theorem cell3174_ok : cell3174.linearCheck = true ∨ cell3174.check = true :=
  Or.inl (by decide +kernel)

def cell3175 : QuadraticCell :=
  ⟨48, ![1, 2, 13, 34, 37], ![18, 30, 162, 414, 450], 6544985/10^8, 277178157/10^8⟩
theorem cell3175_ok : cell3175.linearCheck = true ∨ cell3175.check = true :=
  Or.inr (by decide +kernel)

def cell3176 : QuadraticCell :=
  ⟨48, ![1, 2, 13, 35, 36], ![18, 30, 162, 426, 438], 6544985/10^8, 277770503/10^8⟩
theorem cell3176_ok : cell3176.linearCheck = true ∨ cell3176.check = true :=
  Or.inl (by decide +kernel)

def cell3177 : QuadraticCell :=
  ⟨48, ![1, 2, 13, 35, 37], ![18, 30, 162, 426, 450], 6544985/10^8, 290250053/10^8⟩
theorem cell3177_ok : cell3177.linearCheck = true ∨ cell3177.check = true :=
  Or.inl (by decide +kernel)

def cell3178 : QuadraticCell :=
  ⟨48, ![1, 2, 13, 36, 36], ![18, 30, 162, 438, 438], 6544985/10^8, 290648317/10^8⟩
theorem cell3178_ok : cell3178.linearCheck = true ∨ cell3178.check = true :=
  Or.inl (by decide +kernel)

def cell3179 : QuadraticCell :=
  ⟨48, ![1, 2, 13, 36, 37], ![18, 30, 162, 438, 450], 6544985/10^8, 303157325/10^8⟩
theorem cell3179_ok : cell3179.linearCheck = true ∨ cell3179.check = true :=
  Or.inl (by decide +kernel)

def cell3180 : QuadraticCell :=
  ⟨48, ![1, 2, 13, 37, 37], ![18, 30, 162, 450, 450], 6544985/10^8, 315712667/10^8⟩
theorem cell3180_ok : cell3180.linearCheck = true ∨ cell3180.check = true :=
  Or.inl (by decide +kernel)

def cell3181 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 14, 36], ![18, 30, 174, 174, 438], 6544985/10^8, 274205587/10^8⟩
theorem cell3181_ok : cell3181.linearCheck = true ∨ cell3181.check = true :=
  Or.inr (by decide +kernel)

def cell3182 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 14, 37], ![18, 30, 174, 174, 450], 6544985/10^8, 286248261/10^8⟩
theorem cell3182_ok : cell3182.linearCheck = true ∨ cell3182.check = true :=
  Or.inl (by decide +kernel)

def cell3183 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 14, 38], ![18, 30, 174, 174, 462], 6544985/10^8, 298904487/10^8⟩
theorem cell3183_ok : cell3183.linearCheck = true ∨ cell3183.check = true :=
  Or.inl (by decide +kernel)

def cell3184 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 14, 39], ![18, 30, 174, 174, 474], 6544985/10^8, 311896558/10^8⟩
theorem cell3184_ok : cell3184.linearCheck = true ∨ cell3184.check = true :=
  Or.inl (by decide +kernel)

def cell3185 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 15, 37], ![18, 30, 174, 186, 450], 6544985/10^8, 273283698/10^8⟩
theorem cell3185_ok : cell3185.linearCheck = true ∨ cell3185.check = true :=
  Or.inr (by decide +kernel)

def cell3186 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 15, 38], ![18, 30, 174, 186, 462], 6544985/10^8, 285920491/10^8⟩
theorem cell3186_ok : cell3186.linearCheck = true ∨ cell3186.check = true :=
  Or.inl (by decide +kernel)

def cell3187 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 15, 39], ![18, 30, 174, 186, 474], 6544985/10^8, 298904487/10^8⟩
theorem cell3187_ok : cell3187.linearCheck = true ∨ cell3187.check = true :=
  Or.inl (by decide +kernel)

def cell3188 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 16, 38], ![18, 30, 174, 198, 462], 6544985/10^8, 272840158/10^8⟩
theorem cell3188_ok : cell3188.linearCheck = true ∨ cell3188.check = true :=
  Or.inr (by decide +kernel)

def cell3189 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 16, 39], ![18, 30, 174, 198, 474], 6544985/10^8, 285824840/10^8⟩
theorem cell3189_ok : cell3189.linearCheck = true ∨ cell3189.check = true :=
  Or.inl (by decide +kernel)

def cell3190 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 16, 40], ![18, 30, 174, 198, 486], 6544985/10^8, 298904487/10^8⟩
theorem cell3190_ok : cell3190.linearCheck = true ∨ cell3190.check = true :=
  Or.inl (by decide +kernel)

def cell3191 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 16, 41], ![18, 30, 174, 198, 498], 6544985/10^8, 311857423/10^8⟩
theorem cell3191_ok : cell3191.linearCheck = true ∨ cell3191.check = true :=
  Or.inl (by decide +kernel)

def cell3192 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 17, 39], ![18, 30, 174, 210, 474], 6544985/10^8, 272884889/10^8⟩
theorem cell3192_ok : cell3192.linearCheck = true ∨ cell3192.check = true :=
  Or.inr (by decide +kernel)

def cell3193 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 17, 40], ![18, 30, 174, 210, 486], 6544985/10^8, 285963176/10^8⟩
theorem cell3193_ok : cell3193.linearCheck = true ∨ cell3193.check = true :=
  Or.inl (by decide +kernel)

def cell3194 : QuadraticCell :=
  ⟨48, ![1, 2, 14, 17, 41], ![18, 30, 174, 210, 498], 6544985/10^8, 298904487/10^8⟩
theorem cell3194_ok : cell3194.linearCheck = true ∨ cell3194.check = true :=
  Or.inl (by decide +kernel)

def cell3195 : QuadraticCell :=
  ⟨48, ![1, 2, 15, 15, 38], ![18, 30, 186, 186, 462], 6544985/10^8, 272945723/10^8⟩
theorem cell3195_ok : cell3195.linearCheck = true ∨ cell3195.check = true :=
  Or.inr (by decide +kernel)

def cell3196 : QuadraticCell :=
  ⟨48, ![1, 2, 15, 15, 39], ![18, 30, 186, 186, 474], 6544985/10^8, 285920491/10^8⟩
theorem cell3196_ok : cell3196.linearCheck = true ∨ cell3196.check = true :=
  Or.inl (by decide +kernel)

def cell3197 : QuadraticCell :=
  ⟨48, ![1, 2, 15, 16, 39], ![18, 30, 186, 198, 474], 6544985/10^8, 272840158/10^8⟩
theorem cell3197_ok : cell3197.linearCheck = true ∨ cell3197.check = true :=
  Or.inr (by decide +kernel)

def cell3198 : QuadraticCell :=
  ⟨48, ![1, 2, 15, 16, 40], ![18, 30, 186, 198, 486], 6544985/10^8, 285920491/10^8⟩
theorem cell3198_ok : cell3198.linearCheck = true ∨ cell3198.check = true :=
  Or.inl (by decide +kernel)

def cell3199 : QuadraticCell :=
  ⟨48, ![1, 2, 15, 16, 41], ![18, 30, 186, 198, 498], 6544985/10^8, 298883157/10^8⟩
theorem cell3199_ok : cell3199.linearCheck = true ∨ cell3199.check = true :=
  Or.inl (by decide +kernel)

def cell3200 : QuadraticCell :=
  ⟨48, ![1, 2, 15, 17, 40], ![18, 30, 186, 210, 486], 6544985/10^8, 272969079/10^8⟩
theorem cell3200_ok : cell3200.linearCheck = true ∨ cell3200.check = true :=
  Or.inr (by decide +kernel)

def cell3201 : QuadraticCell :=
  ⟨48, ![1, 2, 15, 17, 41], ![18, 30, 186, 210, 498], 6544985/10^8, 285920491/10^8⟩
theorem cell3201_ok : cell3201.linearCheck = true ∨ cell3201.check = true :=
  Or.inl (by decide +kernel)

def cell3202 : QuadraticCell :=
  ⟨48, ![1, 2, 16, 16, 40], ![18, 30, 198, 198, 486], 6544985/10^8, 272840158/10^8⟩
theorem cell3202_ok : cell3202.linearCheck = true ∨ cell3202.check = true :=
  Or.inr (by decide +kernel)

def cell3203 : QuadraticCell :=
  ⟨48, ![1, 2, 16, 16, 41], ![18, 30, 198, 198, 498], 6544985/10^8, 285802534/10^8⟩
theorem cell3203_ok : cell3203.linearCheck = true ∨ cell3203.check = true :=
  Or.inl (by decide +kernel)

def cell3204 : QuadraticCell :=
  ⟨48, ![1, 2, 16, 17, 36], ![18, 30, 198, 210, 438], 6544985/10^8, 209197626/10^8⟩
theorem cell3204_ok : cell3204.linearCheck = true ∨ cell3204.check = true :=
  Or.inl (by decide +kernel)

def cell3205 : QuadraticCell :=
  ⟨48, ![1, 2, 16, 17, 41], ![18, 30, 198, 210, 498], 6544985/10^8, 272840158/10^8⟩
theorem cell3205_ok : cell3205.linearCheck = true ∨ cell3205.check = true :=
  Or.inr (by decide +kernel)

def cell3206 : QuadraticCell :=
  ⟨48, ![1, 2, 16, 18, 42], ![18, 30, 198, 222, 510], 6544985/10^8, 272840158/10^8⟩
theorem cell3206_ok : cell3206.linearCheck = true ∨ cell3206.check = true :=
  Or.inr (by decide +kernel)

def cell3207 : QuadraticCell :=
  ⟨48, ![1, 2, 16, 18, 43], ![18, 30, 198, 222, 522], 6544985/10^8, 284935979/10^8⟩
theorem cell3207_ok : cell3207.linearCheck = true ∨ cell3207.check = true :=
  Or.inl (by decide +kernel)

def cell3208 : QuadraticCell :=
  ⟨48, ![1, 2, 16, 18, 44], ![18, 30, 198, 222, 534], 6544985/10^8, 296404919/10^8⟩
theorem cell3208_ok : cell3208.linearCheck = true ∨ cell3208.check = true :=
  Or.inl (by decide +kernel)

def cell3209 : QuadraticCell :=
  ⟨48, ![1, 2, 16, 18, 45], ![18, 30, 198, 222, 546], 6544985/10^8, 307131508/10^8⟩
theorem cell3209_ok : cell3209.linearCheck = true ∨ cell3209.check = true :=
  Or.inl (by decide +kernel)

def cell3210 : QuadraticCell :=
  ⟨48, ![1, 2, 16, 19, 43], ![18, 30, 198, 234, 522], 6544985/10^8, 272840158/10^8⟩
theorem cell3210_ok : cell3210.linearCheck = true ∨ cell3210.check = true :=
  Or.inr (by decide +kernel)

def cell3211 : QuadraticCell :=
  ⟨48, ![1, 2, 16, 19, 44], ![18, 30, 198, 234, 534], 6544985/10^8, 284200348/10^8⟩
theorem cell3211_ok : cell3211.linearCheck = true ∨ cell3211.check = true :=
  Or.inl (by decide +kernel)

def cell3212 : QuadraticCell :=
  ⟨48, ![1, 2, 16, 19, 45], ![18, 30, 198, 234, 546], 6544985/10^8, 294810414/10^8⟩
theorem cell3212_ok : cell3212.linearCheck = true ∨ cell3212.check = true :=
  Or.inl (by decide +kernel)

def cell3213 : QuadraticCell :=
  ⟨48, ![1, 2, 17, 17, 36], ![18, 30, 210, 210, 438], 6544985/10^8, 196186289/10^8⟩
theorem cell3213_ok : cell3213.linearCheck = true ∨ cell3213.check = true :=
  Or.inl (by decide +kernel)

def cell3214 : QuadraticCell :=
  ⟨48, ![1, 2, 17, 17, 37], ![18, 30, 210, 210, 450], 6544985/10^8, 208212156/10^8⟩
theorem cell3214_ok : cell3214.linearCheck = true ∨ cell3214.check = true :=
  Or.inl (by decide +kernel)

def cell3215 : QuadraticCell :=
  ⟨48, ![1, 2, 17, 18, 43], ![18, 30, 210, 222, 522], 6544985/10^8, 271953738/10^8⟩
theorem cell3215_ok : cell3215.linearCheck = true ∨ cell3215.check = true :=
  Or.inr (by decide +kernel)

def cell3216 : QuadraticCell :=
  ⟨48, ![1, 2, 17, 18, 44], ![18, 30, 210, 222, 534], 6544985/10^8, 283390267/10^8⟩
theorem cell3216_ok : cell3216.linearCheck = true ∨ cell3216.check = true :=
  Or.inl (by decide +kernel)

def cell3217 : QuadraticCell :=
  ⟨48, ![1, 2, 17, 18, 45], ![18, 30, 210, 222, 546], 6544985/10^8, 294087694/10^8⟩
theorem cell3217_ok : cell3217.linearCheck = true ∨ cell3217.check = true :=
  Or.inl (by decide +kernel)

def cell3218 : QuadraticCell :=
  ⟨48, ![1, 2, 17, 19, 44], ![18, 30, 210, 234, 534], 6544985/10^8, 271209421/10^8⟩
theorem cell3218_ok : cell3218.linearCheck = true ∨ cell3218.check = true :=
  Or.inr (by decide +kernel)

def cell3219 : QuadraticCell :=
  ⟨48, ![1, 2, 17, 19, 45], ![18, 30, 210, 234, 546], 6544985/10^8, 281782777/10^8⟩
theorem cell3219_ok : cell3219.linearCheck = true ∨ cell3219.check = true :=
  Or.inl (by decide +kernel)

def cell3220 : QuadraticCell :=
  ⟨48, ![1, 2, 18, 21, 42], ![18, 30, 222, 258, 510], 6544985/10^8, 215074471/10^8⟩
theorem cell3220_ok : cell3220.linearCheck = true ∨ cell3220.check = true :=
  Or.inr (by decide +kernel)

def cell3221 : QuadraticCell :=
  ⟨48, ![1, 2, 19, 20, 42], ![18, 30, 234, 246, 510], 6544985/10^8, 213033566/10^8⟩
theorem cell3221_ok : cell3221.linearCheck = true ∨ cell3221.check = true :=
  Or.inr (by decide +kernel)

def cell3222 : QuadraticCell :=
  ⟨48, ![1, 2, 19, 21, 42], ![18, 30, 234, 258, 510], 6544985/10^8, 203799718/10^8⟩
theorem cell3222_ok : cell3222.linearCheck = true ∨ cell3222.check = true :=
  Or.inl (by decide +kernel)

def cell3223 : QuadraticCell :=
  ⟨48, ![1, 2, 19, 21, 43], ![18, 30, 234, 258, 522], 6544985/10^8, 215074471/10^8⟩
theorem cell3223_ok : cell3223.linearCheck = true ∨ cell3223.check = true :=
  Or.inr (by decide +kernel)

def cell3224 : QuadraticCell :=
  ⟨48, ![1, 3, 4, 20, 20], ![18, 42, 54, 246, 246], 6544985/10^8, 282573984/10^8⟩
theorem cell3224_ok : cell3224.linearCheck = true ∨ cell3224.check = true :=
  Or.inl (by decide +kernel)

def cell3225 : QuadraticCell :=
  ⟨48, ![1, 3, 4, 20, 21], ![18, 42, 54, 246, 258], 6544985/10^8, 270333552/10^8⟩
theorem cell3225_ok : cell3225.linearCheck = true ∨ cell3225.check = true :=
  Or.inr (by decide +kernel)

def cell3226 : QuadraticCell :=
  ⟨48, ![1, 3, 4, 30, 33], ![18, 42, 54, 366, 402], 6544985/10^8, 277483451/10^8⟩
theorem cell3226_ok : cell3226.linearCheck = true ∨ cell3226.check = true :=
  Or.inr (by decide +kernel)

def cell3227 : QuadraticCell :=
  ⟨48, ![1, 3, 4, 31, 32], ![18, 42, 54, 378, 390], 6544985/10^8, 276362512/10^8⟩
theorem cell3227_ok : cell3227.linearCheck = true ∨ cell3227.check = true :=
  Or.inr (by decide +kernel)

def cell3228 : QuadraticCell :=
  ⟨48, ![1, 3, 4, 31, 33], ![18, 42, 54, 378, 402], 6544985/10^8, 289199659/10^8⟩
theorem cell3228_ok : cell3228.linearCheck = true ∨ cell3228.check = true :=
  Or.inl (by decide +kernel)

def cell3229 : QuadraticCell :=
  ⟨48, ![1, 3, 4, 32, 32], ![18, 42, 54, 390, 390], 6544985/10^8, 288773965/10^8⟩
theorem cell3229_ok : cell3229.linearCheck = true ∨ cell3229.check = true :=
  Or.inl (by decide +kernel)

def cell3230 : QuadraticCell :=
  ⟨48, ![1, 3, 4, 32, 33], ![18, 42, 54, 390, 402], 6544985/10^8, 301645297/10^8⟩
theorem cell3230_ok : cell3230.linearCheck = true ∨ cell3230.check = true :=
  Or.inl (by decide +kernel)

def cell3231 : QuadraticCell :=
  ⟨48, ![1, 3, 4, 33, 33], ![18, 42, 54, 402, 402], 6544985/10^8, 314533898/10^8⟩
theorem cell3231_ok : cell3231.linearCheck = true ∨ cell3231.check = true :=
  Or.inl (by decide +kernel)

def cell3232 : QuadraticCell :=
  ⟨48, ![1, 3, 5, 20, 20], ![18, 42, 66, 246, 246], 6544985/10^8, 285097633/10^8⟩
theorem cell3232_ok : cell3232.linearCheck = true ∨ cell3232.check = true :=
  Or.inl (by decide +kernel)

def cell3233 : QuadraticCell :=
  ⟨48, ![1, 3, 5, 20, 21], ![18, 42, 66, 246, 258], 6544985/10^8, 272656800/10^8⟩
theorem cell3233_ok : cell3233.linearCheck = true ∨ cell3233.check = true :=
  Or.inr (by decide +kernel)

def cell3234 : QuadraticCell :=
  ⟨48, ![1, 3, 5, 31, 33], ![18, 42, 66, 378, 402], 6544985/10^8, 279431595/10^8⟩
theorem cell3234_ok : cell3234.linearCheck = true ∨ cell3234.check = true :=
  Or.inl (by decide +kernel)

def cell3235 : QuadraticCell :=
  ⟨48, ![1, 3, 5, 32, 32], ![18, 42, 66, 390, 390], 6544985/10^8, 278955513/10^8⟩
theorem cell3235_ok : cell3235.linearCheck = true ∨ cell3235.check = true :=
  Or.inl (by decide +kernel)

def cell3236 : QuadraticCell :=
  ⟨48, ![1, 3, 5, 32, 33], ![18, 42, 66, 390, 402], 6544985/10^8, 291752124/10^8⟩
theorem cell3236_ok : cell3236.linearCheck = true ∨ cell3236.check = true :=
  Or.inl (by decide +kernel)

def cell3237 : QuadraticCell :=
  ⟨48, ![1, 3, 5, 33, 33], ![18, 42, 66, 402, 402], 6544985/10^8, 304572867/10^8⟩
theorem cell3237_ok : cell3237.linearCheck = true ∨ cell3237.check = true :=
  Or.inl (by decide +kernel)

def cell3238 : QuadraticCell :=
  ⟨48, ![1, 3, 6, 23, 23], ![18, 42, 78, 282, 282], 6544985/10^8, 216472603/10^8⟩
theorem cell3238_ok : cell3238.linearCheck = true ∨ cell3238.check = true :=
  Or.inr (by decide +kernel)

def cell3239 : QuadraticCell :=
  ⟨48, ![1, 3, 6, 28, 30], ![18, 42, 78, 342, 366], 6544985/10^8, 204782316/10^8⟩
theorem cell3239_ok : cell3239.linearCheck = true ∨ cell3239.check = true :=
  Or.inl (by decide +kernel)

def cell3240 : QuadraticCell :=
  ⟨48, ![1, 3, 6, 28, 31], ![18, 42, 78, 342, 378], 6544985/10^8, 214996511/10^8⟩
theorem cell3240_ok : cell3240.linearCheck = true ∨ cell3240.check = true :=
  Or.inr (by decide +kernel)

def cell3241 : QuadraticCell :=
  ⟨48, ![1, 3, 6, 29, 30], ![18, 42, 78, 354, 366], 6544985/10^8, 212593171/10^8⟩
theorem cell3241_ok : cell3241.linearCheck = true ∨ cell3241.check = true :=
  Or.inr (by decide +kernel)

def cell3242 : QuadraticCell :=
  ⟨48, ![1, 3, 6, 30, 30], ![18, 42, 78, 366, 366], 6544985/10^8, 222126322/10^8⟩
theorem cell3242_ok : cell3242.linearCheck = true ∨ cell3242.check = true :=
  Or.inr (by decide +kernel)

def cell3243 : QuadraticCell :=
  ⟨48, ![1, 3, 6, 32, 33], ![18, 42, 78, 390, 402], 6544985/10^8, 281028552/10^8⟩
theorem cell3243_ok : cell3243.linearCheck = true ∨ cell3243.check = true :=
  Or.inl (by decide +kernel)

def cell3244 : QuadraticCell :=
  ⟨48, ![1, 3, 6, 33, 33], ![18, 42, 78, 402, 402], 6544985/10^8, 293779202/10^8⟩
theorem cell3244_ok : cell3244.linearCheck = true ∨ cell3244.check = true :=
  Or.inl (by decide +kernel)

def cell3245 : QuadraticCell :=
  ⟨48, ![1, 3, 7, 23, 23], ![18, 42, 90, 282, 282], 6544985/10^8, 215065849/10^8⟩
theorem cell3245_ok : cell3245.linearCheck = true ∨ cell3245.check = true :=
  Or.inr (by decide +kernel)

def cell3246 : QuadraticCell :=
  ⟨48, ![1, 3, 7, 28, 30], ![18, 42, 90, 342, 366], 6544985/10^8, 194911005/10^8⟩
theorem cell3246_ok : cell3246.linearCheck = true ∨ cell3246.check = true :=
  Or.inl (by decide +kernel)

def cell3247 : QuadraticCell :=
  ⟨48, ![1, 3, 7, 28, 31], ![18, 42, 90, 342, 378], 6544985/10^8, 204782316/10^8⟩
theorem cell3247_ok : cell3247.linearCheck = true ∨ cell3247.check = true :=
  Or.inl (by decide +kernel)

def cell3248 : QuadraticCell :=
  ⟨48, ![1, 3, 7, 29, 30], ![18, 42, 90, 354, 366], 6544985/10^8, 202286465/10^8⟩
theorem cell3248_ok : cell3248.linearCheck = true ∨ cell3248.check = true :=
  Or.inl (by decide +kernel)

def cell3249 : QuadraticCell :=
  ⟨48, ![1, 3, 7, 29, 31], ![18, 42, 90, 354, 378], 6544985/10^8, 212593171/10^8⟩
theorem cell3249_ok : cell3249.linearCheck = true ∨ cell3249.check = true :=
  Or.inr (by decide +kernel)

def cell3250 : QuadraticCell :=
  ⟨48, ![1, 3, 7, 30, 30], ![18, 42, 90, 366, 366], 6544985/10^8, 211482347/10^8⟩
theorem cell3250_ok : cell3250.linearCheck = true ∨ cell3250.check = true :=
  Or.inl (by decide +kernel)

def cell3251 : QuadraticCell :=
  ⟨48, ![1, 3, 7, 33, 33], ![18, 42, 90, 402, 402], 6544985/10^8, 282253152/10^8⟩
theorem cell3251_ok : cell3251.linearCheck = true ∨ cell3251.check = true :=
  Or.inl (by decide +kernel)

def cell3252 : QuadraticCell :=
  ⟨48, ![1, 3, 8, 30, 30], ![18, 42, 102, 366, 366], 6544985/10^8, 200148858/10^8⟩
theorem cell3252_ok : cell3252.linearCheck = true ∨ cell3252.check = true :=
  Or.inl (by decide +kernel)

def cell3253 : QuadraticCell :=
  ⟨48, ![1, 3, 8, 30, 31], ![18, 42, 102, 366, 378], 6544985/10^8, 210560223/10^8⟩
theorem cell3253_ok : cell3253.linearCheck = true ∨ cell3253.check = true :=
  Or.inl (by decide +kernel)

def cell3254 : QuadraticCell :=
  ⟨48, ![1, 3, 8, 32, 35], ![18, 42, 102, 390, 426], 6544985/10^8, 283526425/10^8⟩
theorem cell3254_ok : cell3254.linearCheck = true ∨ cell3254.check = true :=
  Or.inl (by decide +kernel)

def cell3255 : QuadraticCell :=
  ⟨48, ![1, 3, 8, 33, 34], ![18, 42, 102, 402, 414], 6544985/10^8, 283089387/10^8⟩
theorem cell3255_ok : cell3255.linearCheck = true ∨ cell3255.check = true :=
  Or.inl (by decide +kernel)

def cell3256 : QuadraticCell :=
  ⟨48, ![1, 3, 8, 33, 35], ![18, 42, 102, 402, 426], 6544985/10^8, 296169557/10^8⟩
theorem cell3256_ok : cell3256.linearCheck = true ∨ cell3256.check = true :=
  Or.inl (by decide +kernel)

def cell3257 : QuadraticCell :=
  ⟨48, ![1, 3, 9, 30, 30], ![18, 42, 114, 366, 366], 6544985/10^8, 188213371/10^8⟩
theorem cell3257_ok : cell3257.linearCheck = true ∨ cell3257.check = true :=
  Or.inl (by decide +kernel)

def cell3258 : QuadraticCell :=
  ⟨48, ![1, 3, 9, 30, 31], ![18, 42, 114, 366, 378], 6544985/10^8, 198418170/10^8⟩
theorem cell3258_ok : cell3258.linearCheck = true ∨ cell3258.check = true :=
  Or.inl (by decide +kernel)

def cell3259 : QuadraticCell :=
  ⟨48, ![1, 3, 9, 30, 32], ![18, 42, 114, 366, 390], 6544985/10^8, 209845152/10^8⟩
theorem cell3259_ok : cell3259.linearCheck = true ∨ cell3259.check = true :=
  Or.inl (by decide +kernel)

def cell3260 : QuadraticCell :=
  ⟨48, ![1, 3, 9, 31, 31], ![18, 42, 114, 378, 378], 6544985/10^8, 208943707/10^8⟩
theorem cell3260_ok : cell3260.linearCheck = true ∨ cell3260.check = true :=
  Or.inl (by decide +kernel)

def cell3261 : QuadraticCell :=
  ⟨48, ![1, 3, 9, 33, 35], ![18, 42, 114, 402, 426], 6544985/10^8, 283526425/10^8⟩
theorem cell3261_ok : cell3261.linearCheck = true ∨ cell3261.check = true :=
  Or.inl (by decide +kernel)

def cell3262 : QuadraticCell :=
  ⟨48, ![1, 3, 10, 34, 36], ![18, 42, 126, 414, 438], 6544985/10^8, 296505560/10^8⟩
theorem cell3262_ok : cell3262.linearCheck = true ∨ cell3262.check = true :=
  Or.inl (by decide +kernel)

def cell3263 : QuadraticCell :=
  ⟨48, ![1, 3, 10, 34, 37], ![18, 42, 126, 414, 450], 6544985/10^8, 309187811/10^8⟩
theorem cell3263_ok : cell3263.linearCheck = true ∨ cell3263.check = true :=
  Or.inl (by decide +kernel)

def cell3264 : QuadraticCell :=
  ⟨48, ![1, 3, 10, 35, 36], ![18, 42, 126, 426, 438], 6544985/10^8, 309585676/10^8⟩
theorem cell3264_ok : cell3264.linearCheck = true ∨ cell3264.check = true :=
  Or.inl (by decide +kernel)

def cell3265 : QuadraticCell :=
  ⟨48, ![1, 3, 10, 35, 37], ![18, 42, 126, 426, 450], 6544985/10^8, 322266026/10^8⟩
theorem cell3265_ok : cell3265.linearCheck = true ∨ cell3265.check = true :=
  Or.inl (by decide +kernel)

def cell3266 : QuadraticCell :=
  ⟨48, ![1, 3, 11, 34, 36], ![18, 42, 138, 414, 438], 6544985/10^8, 283425492/10^8⟩
theorem cell3266_ok : cell3266.linearCheck = true ∨ cell3266.check = true :=
  Or.inl (by decide +kernel)

def cell3267 : QuadraticCell :=
  ⟨48, ![1, 3, 11, 34, 37], ![18, 42, 138, 414, 450], 6544985/10^8, 296109810/10^8⟩
theorem cell3267_ok : cell3267.linearCheck = true ∨ cell3267.check = true :=
  Or.inl (by decide +kernel)

def cell3268 : QuadraticCell :=
  ⟨48, ![1, 3, 11, 35, 36], ![18, 42, 138, 426, 438], 6544985/10^8, 296505560/10^8⟩
theorem cell3268_ok : cell3268.linearCheck = true ∨ cell3268.check = true :=
  Or.inl (by decide +kernel)

def cell3269 : QuadraticCell :=
  ⟨48, ![1, 3, 11, 35, 37], ![18, 42, 138, 426, 450], 6544985/10^8, 309187811/10^8⟩
theorem cell3269_ok : cell3269.linearCheck = true ∨ cell3269.check = true :=
  Or.inl (by decide +kernel)

def cell3270 : QuadraticCell :=
  ⟨48, ![1, 3, 12, 34, 37], ![18, 42, 150, 414, 450], 6544985/10^8, 283112532/10^8⟩
theorem cell3270_ok : cell3270.linearCheck = true ∨ cell3270.check = true :=
  Or.inl (by decide +kernel)

def cell3271 : QuadraticCell :=
  ⟨48, ![1, 3, 12, 35, 36], ![18, 42, 150, 426, 438], 6544985/10^8, 283526425/10^8⟩
theorem cell3271_ok : cell3271.linearCheck = true ∨ cell3271.check = true :=
  Or.inl (by decide +kernel)

def cell3272 : QuadraticCell :=
  ⟨48, ![1, 3, 12, 35, 37], ![18, 42, 150, 426, 450], 6544985/10^8, 296191679/10^8⟩
theorem cell3272_ok : cell3272.linearCheck = true ∨ cell3272.check = true :=
  Or.inl (by decide +kernel)

def cell3273 : QuadraticCell :=
  ⟨48, ![1, 3, 12, 36, 36], ![18, 42, 150, 438, 438], 6544985/10^8, 296505560/10^8⟩
theorem cell3273_ok : cell3273.linearCheck = true ∨ cell3273.check = true :=
  Or.inl (by decide +kernel)

def cell3274 : QuadraticCell :=
  ⟨48, ![1, 3, 12, 36, 37], ![18, 42, 150, 438, 450], 6544985/10^8, 309187811/10^8⟩
theorem cell3274_ok : cell3274.linearCheck = true ∨ cell3274.check = true :=
  Or.inl (by decide +kernel)

def cell3275 : QuadraticCell :=
  ⟨48, ![1, 3, 12, 37, 37], ![18, 42, 150, 450, 450], 6544985/10^8, 321901947/10^8⟩
theorem cell3275_ok : cell3275.linearCheck = true ∨ cell3275.check = true :=
  Or.inl (by decide +kernel)

def cell3276 : QuadraticCell :=
  ⟨48, ![1, 3, 13, 35, 37], ![18, 42, 162, 426, 450], 6544985/10^8, 283526425/10^8⟩
theorem cell3276_ok : cell3276.linearCheck = true ∨ cell3276.check = true :=
  Or.inl (by decide +kernel)

def cell3277 : QuadraticCell :=
  ⟨48, ![1, 3, 13, 36, 36], ![18, 42, 162, 438, 438], 6544985/10^8, 283859468/10^8⟩
theorem cell3277_ok : cell3277.linearCheck = true ∨ cell3277.check = true :=
  Or.inl (by decide +kernel)

def cell3278 : QuadraticCell :=
  ⟨48, ![1, 3, 13, 36, 37], ![18, 42, 162, 438, 450], 6544985/10^8, 296505560/10^8⟩
theorem cell3278_ok : cell3278.linearCheck = true ∨ cell3278.check = true :=
  Or.inl (by decide +kernel)

def cell3279 : QuadraticCell :=
  ⟨48, ![1, 3, 13, 37, 37], ![18, 42, 162, 450, 450], 6544985/10^8, 309187811/10^8⟩
theorem cell3279_ok : cell3279.linearCheck = true ∨ cell3279.check = true :=
  Or.inl (by decide +kernel)

def cell3280 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 14, 36], ![18, 42, 174, 174, 438], 6544985/10^8, 276443367/10^8⟩
theorem cell3280_ok : cell3280.linearCheck = true ∨ cell3280.check = true :=
  Or.inr (by decide +kernel)

def cell3281 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 14, 37], ![18, 42, 174, 174, 450], 6544985/10^8, 288239014/10^8⟩
theorem cell3281_ok : cell3281.linearCheck = true ∨ cell3281.check = true :=
  Or.inl (by decide +kernel)

def cell3282 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 14, 38], ![18, 42, 174, 174, 462], 6544985/10^8, 300737240/10^8⟩
theorem cell3282_ok : cell3282.linearCheck = true ∨ cell3282.check = true :=
  Or.inl (by decide +kernel)

def cell3283 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 14, 39], ![18, 42, 174, 174, 474], 6544985/10^8, 313653405/10^8⟩
theorem cell3283_ok : cell3283.linearCheck = true ∨ cell3283.check = true :=
  Or.inl (by decide +kernel)

def cell3284 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 15, 37], ![18, 42, 174, 186, 450], 6544985/10^8, 275368193/10^8⟩
theorem cell3284_ok : cell3284.linearCheck = true ∨ cell3284.check = true :=
  Or.inr (by decide +kernel)

def cell3285 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 15, 38], ![18, 42, 174, 186, 462], 6544985/10^8, 287835930/10^8⟩
theorem cell3285_ok : cell3285.linearCheck = true ∨ cell3285.check = true :=
  Or.inl (by decide +kernel)

def cell3286 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 15, 39], ![18, 42, 174, 186, 474], 6544985/10^8, 300737240/10^8⟩
theorem cell3286_ok : cell3286.linearCheck = true ∨ cell3286.check = true :=
  Or.inl (by decide +kernel)

def cell3287 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 16, 38], ![18, 42, 174, 198, 462], 6544985/10^8, 274765500/10^8⟩
theorem cell3287_ok : cell3287.linearCheck = true ∨ cell3287.check = true :=
  Or.inr (by decide +kernel)

def cell3288 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 16, 39], ![18, 42, 174, 198, 474], 6544985/10^8, 287663288/10^8⟩
theorem cell3288_ok : cell3288.linearCheck = true ∨ cell3288.check = true :=
  Or.inl (by decide +kernel)

def cell3289 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 16, 40], ![18, 42, 174, 198, 486], 6544985/10^8, 300737240/10^8⟩
theorem cell3289_ok : cell3289.linearCheck = true ∨ cell3289.check = true :=
  Or.inl (by decide +kernel)

def cell3290 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 16, 41], ![18, 42, 174, 198, 498], 6544985/10^8, 313755664/10^8⟩
theorem cell3290_ok : cell3290.linearCheck = true ∨ cell3290.check = true :=
  Or.inl (by decide +kernel)

def cell3291 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 17, 39], ![18, 42, 174, 210, 474], 6544985/10^8, 274648724/10^8⟩
theorem cell3291_ok : cell3291.linearCheck = true ∨ cell3291.check = true :=
  Or.inr (by decide +kernel)

def cell3292 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 17, 40], ![18, 42, 174, 210, 486], 6544985/10^8, 287724459/10^8⟩
theorem cell3292_ok : cell3292.linearCheck = true ∨ cell3292.check = true :=
  Or.inl (by decide +kernel)

def cell3293 : QuadraticCell :=
  ⟨48, ![1, 3, 14, 17, 41], ![18, 42, 174, 210, 498], 6544985/10^8, 300737240/10^8⟩
theorem cell3293_ok : cell3293.linearCheck = true ∨ cell3293.check = true :=
  Or.inl (by decide +kernel)

def cell3294 : QuadraticCell :=
  ⟨48, ![1, 3, 15, 15, 38], ![18, 42, 186, 186, 462], 6544985/10^8, 274951564/10^8⟩
theorem cell3294_ok : cell3294.linearCheck = true ∨ cell3294.check = true :=
  Or.inr (by decide +kernel)

def cell3295 : QuadraticCell :=
  ⟨48, ![1, 3, 15, 15, 39], ![18, 42, 186, 186, 474], 6544985/10^8, 287835930/10^8⟩
theorem cell3295_ok : cell3295.linearCheck = true ∨ cell3295.check = true :=
  Or.inl (by decide +kernel)

def cell3296 : QuadraticCell :=
  ⟨48, ![1, 3, 15, 16, 39], ![18, 42, 186, 198, 474], 6544985/10^8, 274765500/10^8⟩
theorem cell3296_ok : cell3296.linearCheck = true ∨ cell3296.check = true :=
  Or.inr (by decide +kernel)

def cell3297 : QuadraticCell :=
  ⟨48, ![1, 3, 15, 16, 40], ![18, 42, 186, 198, 486], 6544985/10^8, 287835930/10^8⟩
theorem cell3297_ok : cell3297.linearCheck = true ∨ cell3297.check = true :=
  Or.inl (by decide +kernel)

def cell3298 : QuadraticCell :=
  ⟨48, ![1, 3, 15, 16, 41], ![18, 42, 186, 198, 498], 6544985/10^8, 300863268/10^8⟩
theorem cell3298_ok : cell3298.linearCheck = true ∨ cell3298.check = true :=
  Or.inl (by decide +kernel)

def cell3299 : QuadraticCell :=
  ⟨48, ![1, 3, 15, 17, 40], ![18, 42, 186, 210, 486], 6544985/10^8, 274813653/10^8⟩
theorem cell3299_ok : cell3299.linearCheck = true ∨ cell3299.check = true :=
  Or.inr (by decide +kernel)

def cell3300 : QuadraticCell :=
  ⟨48, ![1, 3, 15, 17, 41], ![18, 42, 186, 210, 498], 6544985/10^8, 287835930/10^8⟩
theorem cell3300_ok : cell3300.linearCheck = true ∨ cell3300.check = true :=
  Or.inl (by decide +kernel)

def cell3301 : QuadraticCell :=
  ⟨48, ![1, 3, 16, 16, 40], ![18, 42, 198, 198, 486], 6544985/10^8, 274765500/10^8⟩
theorem cell3301_ok : cell3301.linearCheck = true ∨ cell3301.check = true :=
  Or.inr (by decide +kernel)

def cell3302 : QuadraticCell :=
  ⟨48, ![1, 3, 16, 16, 41], ![18, 42, 198, 198, 498], 6544985/10^8, 287795041/10^8⟩
theorem cell3302_ok : cell3302.linearCheck = true ∨ cell3302.check = true :=
  Or.inl (by decide +kernel)

def cell3303 : QuadraticCell :=
  ⟨48, ![1, 3, 16, 17, 36], ![18, 42, 198, 210, 438], 6544985/10^8, 211702563/10^8⟩
theorem cell3303_ok : cell3303.linearCheck = true ∨ cell3303.check = true :=
  Or.inl (by decide +kernel)

def cell3304 : QuadraticCell :=
  ⟨48, ![1, 3, 16, 17, 41], ![18, 42, 198, 210, 498], 6544985/10^8, 274765500/10^8⟩
theorem cell3304_ok : cell3304.linearCheck = true ∨ cell3304.check = true :=
  Or.inr (by decide +kernel)

def cell3305 : QuadraticCell :=
  ⟨48, ![1, 3, 16, 18, 42], ![18, 42, 198, 222, 510], 6544985/10^8, 274765500/10^8⟩
theorem cell3305_ok : cell3305.linearCheck = true ∨ cell3305.check = true :=
  Or.inr (by decide +kernel)

def cell3306 : QuadraticCell :=
  ⟨48, ![1, 3, 16, 18, 43], ![18, 42, 198, 222, 522], 6544985/10^8, 287078288/10^8⟩
theorem cell3306_ok : cell3306.linearCheck = true ∨ cell3306.check = true :=
  Or.inl (by decide +kernel)

def cell3307 : QuadraticCell :=
  ⟨48, ![1, 3, 16, 18, 44], ![18, 42, 198, 222, 534], 6544985/10^8, 298813702/10^8⟩
theorem cell3307_ok : cell3307.linearCheck = true ∨ cell3307.check = true :=
  Or.inl (by decide +kernel)

def cell3308 : QuadraticCell :=
  ⟨48, ![1, 3, 16, 18, 45], ![18, 42, 198, 222, 546], 6544985/10^8, 309847530/10^8⟩
theorem cell3308_ok : cell3308.linearCheck = true ∨ cell3308.check = true :=
  Or.inl (by decide +kernel)

def cell3309 : QuadraticCell :=
  ⟨48, ![1, 3, 16, 19, 43], ![18, 42, 198, 234, 522], 6544985/10^8, 274765500/10^8⟩
theorem cell3309_ok : cell3309.linearCheck = true ∨ cell3309.check = true :=
  Or.inr (by decide +kernel)

def cell3310 : QuadraticCell :=
  ⟨48, ![1, 3, 16, 19, 44], ![18, 42, 198, 234, 534], 6544985/10^8, 286413142/10^8⟩
theorem cell3310_ok : cell3310.linearCheck = true ∨ cell3310.check = true :=
  Or.inl (by decide +kernel)

def cell3311 : QuadraticCell :=
  ⟨48, ![1, 3, 16, 19, 45], ![18, 42, 198, 234, 546], 6544985/10^8, 297351317/10^8⟩
theorem cell3311_ok : cell3311.linearCheck = true ∨ cell3311.check = true :=
  Or.inl (by decide +kernel)

def cell3312 : QuadraticCell :=
  ⟨48, ![1, 3, 17, 17, 36], ![18, 42, 210, 210, 438], 6544985/10^8, 198632372/10^8⟩
theorem cell3312_ok : cell3312.linearCheck = true ∨ cell3312.check = true :=
  Or.inl (by decide +kernel)

def cell3313 : QuadraticCell :=
  ⟨48, ![1, 3, 17, 17, 37], ![18, 42, 210, 210, 450], 6544985/10^8, 210308088/10^8⟩
theorem cell3313_ok : cell3313.linearCheck = true ∨ cell3313.check = true :=
  Or.inl (by decide +kernel)

def cell3314 : QuadraticCell :=
  ⟨48, ![1, 3, 17, 18, 43], ![18, 42, 210, 222, 522], 6544985/10^8, 274035942/10^8⟩
theorem cell3314_ok : cell3314.linearCheck = true ∨ cell3314.check = true :=
  Or.inr (by decide +kernel)

def cell3315 : QuadraticCell :=
  ⟨48, ![1, 3, 17, 18, 44], ![18, 42, 210, 222, 534], 6544985/10^8, 285753787/10^8⟩
theorem cell3315_ok : cell3315.linearCheck = true ∨ cell3315.check = true :=
  Or.inl (by decide +kernel)

def cell3316 : QuadraticCell :=
  ⟨48, ![1, 3, 17, 18, 45], ![18, 42, 210, 222, 546], 6544985/10^8, 296773872/10^8⟩
theorem cell3316_ok : cell3316.linearCheck = true ∨ cell3316.check = true :=
  Or.inl (by decide +kernel)

def cell3317 : QuadraticCell :=
  ⟨48, ![1, 3, 17, 19, 44], ![18, 42, 210, 234, 534], 6544985/10^8, 273365379/10^8⟩
theorem cell3317_ok : cell3317.linearCheck = true ∨ cell3317.check = true :=
  Or.inr (by decide +kernel)

def cell3318 : QuadraticCell :=
  ⟨48, ![1, 3, 17, 19, 45], ![18, 42, 210, 234, 546], 6544985/10^8, 284284347/10^8⟩
theorem cell3318_ok : cell3318.linearCheck = true ∨ cell3318.check = true :=
  Or.inl (by decide +kernel)

def cell3319 : QuadraticCell :=
  ⟨48, ![1, 3, 18, 21, 42], ![18, 42, 222, 258, 510], 6544985/10^8, 215570014/10^8⟩
theorem cell3319_ok : cell3319.linearCheck = true ∨ cell3319.check = true :=
  Or.inr (by decide +kernel)

def cell3320 : QuadraticCell :=
  ⟨48, ![1, 3, 19, 20, 42], ![18, 42, 234, 246, 510], 6544985/10^8, 213699733/10^8⟩
theorem cell3320_ok : cell3320.linearCheck = true ∨ cell3320.check = true :=
  Or.inr (by decide +kernel)

def cell3321 : QuadraticCell :=
  ⟨48, ![1, 3, 19, 21, 42], ![18, 42, 234, 258, 510], 6544985/10^8, 203903470/10^8⟩
theorem cell3321_ok : cell3321.linearCheck = true ∨ cell3321.check = true :=
  Or.inl (by decide +kernel)

def cell3322 : QuadraticCell :=
  ⟨48, ![1, 3, 19, 21, 43], ![18, 42, 234, 258, 522], 6544985/10^8, 215570014/10^8⟩
theorem cell3322_ok : cell3322.linearCheck = true ∨ cell3322.check = true :=
  Or.inr (by decide +kernel)

def cell3323 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 18, 20], ![18, 54, 54, 222, 246], 6544985/10^8, 312696146/10^8⟩
theorem cell3323_ok : cell3323.linearCheck = true ∨ cell3323.check = true :=
  Or.inl (by decide +kernel)

def cell3324 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 18, 21], ![18, 54, 54, 222, 258], 6544985/10^8, 300221431/10^8⟩
theorem cell3324_ok : cell3324.linearCheck = true ∨ cell3324.check = true :=
  Or.inl (by decide +kernel)

def cell3325 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 19, 20], ![18, 54, 54, 234, 246], 6544985/10^8, 299625068/10^8⟩
theorem cell3325_ok : cell3325.linearCheck = true ∨ cell3325.check = true :=
  Or.inl (by decide +kernel)

def cell3326 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 19, 21], ![18, 54, 54, 234, 258], 6544985/10^8, 287158066/10^8⟩
theorem cell3326_ok : cell3326.linearCheck = true ∨ cell3326.check = true :=
  Or.inl (by decide +kernel)

def cell3327 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 20, 20], ![18, 54, 54, 246, 246], 6544985/10^8, 286741396/10^8⟩
theorem cell3327_ok : cell3327.linearCheck = true ∨ cell3327.check = true :=
  Or.inl (by decide +kernel)

def cell3328 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 20, 21], ![18, 54, 54, 246, 258], 6544985/10^8, 274307271/10^8⟩
theorem cell3328_ok : cell3328.linearCheck = true ∨ cell3328.check = true :=
  Or.inr (by decide +kernel)

def cell3329 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 21, 25], ![18, 54, 54, 258, 306], 6544985/10^8, 223539090/10^8⟩
theorem cell3329_ok : cell3329.linearCheck = true ∨ cell3329.check = true :=
  Or.inr (by decide +kernel)

def cell3330 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 22, 24], ![18, 54, 54, 270, 294], 6544985/10^8, 219871618/10^8⟩
theorem cell3330_ok : cell3330.linearCheck = true ∨ cell3330.check = true :=
  Or.inr (by decide +kernel)

def cell3331 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 22, 25], ![18, 54, 54, 270, 306], 6544985/10^8, 212976073/10^8⟩
theorem cell3331_ok : cell3331.linearCheck = true ∨ cell3331.check = true :=
  Or.inr (by decide +kernel)

def cell3332 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 23, 23], ![18, 54, 54, 282, 282], 6544985/10^8, 218655012/10^8⟩
theorem cell3332_ok : cell3332.linearCheck = true ∨ cell3332.check = true :=
  Or.inr (by decide +kernel)

def cell3333 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 23, 24], ![18, 54, 54, 282, 294], 6544985/10^8, 210289439/10^8⟩
theorem cell3333_ok : cell3333.linearCheck = true ∨ cell3333.check = true :=
  Or.inl (by decide +kernel)

def cell3334 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 23, 25], ![18, 54, 54, 282, 306], 6544985/10^8, 203881025/10^8⟩
theorem cell3334_ok : cell3334.linearCheck = true ∨ cell3334.check = true :=
  Or.inl (by decide +kernel)

def cell3335 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 28, 30], ![18, 54, 54, 342, 366], 6544985/10^8, 215290940/10^8⟩
theorem cell3335_ok : cell3335.linearCheck = true ∨ cell3335.check = true :=
  Or.inr (by decide +kernel)

def cell3336 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 31, 33], ![18, 54, 54, 378, 402], 6544985/10^8, 280671593/10^8⟩
theorem cell3336_ok : cell3336.linearCheck = true ∨ cell3336.check = true :=
  Or.inl (by decide +kernel)

def cell3337 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 32, 32], ![18, 54, 54, 390, 390], 6544985/10^8, 280188569/10^8⟩
theorem cell3337_ok : cell3337.linearCheck = true ∨ cell3337.check = true :=
  Or.inl (by decide +kernel)

def cell3338 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 32, 33], ![18, 54, 54, 390, 402], 6544985/10^8, 292973765/10^8⟩
theorem cell3338_ok : cell3338.linearCheck = true ∨ cell3338.check = true :=
  Or.inl (by decide +kernel)

def cell3339 : QuadraticCell :=
  ⟨48, ![1, 4, 4, 33, 33], ![18, 54, 54, 402, 402], 6544985/10^8, 305783952/10^8⟩
theorem cell3339_ok : cell3339.linearCheck = true ∨ cell3339.check = true :=
  Or.inl (by decide +kernel)

def cell3340 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 18, 20], ![18, 54, 66, 222, 246], 6544985/10^8, 315864349/10^8⟩
theorem cell3340_ok : cell3340.linearCheck = true ∨ cell3340.check = true :=
  Or.inl (by decide +kernel)

def cell3341 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 18, 21], ![18, 54, 66, 222, 258], 6544985/10^8, 303237881/10^8⟩
theorem cell3341_ok : cell3341.linearCheck = true ∨ cell3341.check = true :=
  Or.inl (by decide +kernel)

def cell3342 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 19, 20], ![18, 54, 66, 234, 246], 6544985/10^8, 302783784/10^8⟩
theorem cell3342_ok : cell3342.linearCheck = true ∨ cell3342.check = true :=
  Or.inl (by decide +kernel)

def cell3343 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 19, 21], ![18, 54, 66, 234, 258], 6544985/10^8, 290157699/10^8⟩
theorem cell3343_ok : cell3343.linearCheck = true ∨ cell3343.check = true :=
  Or.inl (by decide +kernel)

def cell3344 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 20, 20], ![18, 54, 66, 246, 246], 6544985/10^8, 289814613/10^8⟩
theorem cell3344_ok : cell3344.linearCheck = true ∨ cell3344.check = true :=
  Or.inl (by decide +kernel)

def cell3345 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 20, 21], ![18, 54, 66, 246, 258], 6544985/10^8, 277209773/10^8⟩
theorem cell3345_ok : cell3345.linearCheck = true ∨ cell3345.check = true :=
  Or.inr (by decide +kernel)

def cell3346 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 21, 25], ![18, 54, 66, 258, 306], 6544985/10^8, 224457691/10^8⟩
theorem cell3346_ok : cell3346.linearCheck = true ∨ cell3346.check = true :=
  Or.inr (by decide +kernel)

def cell3347 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 22, 24], ![18, 54, 66, 270, 294], 6544985/10^8, 221004741/10^8⟩
theorem cell3347_ok : cell3347.linearCheck = true ∨ cell3347.check = true :=
  Or.inr (by decide +kernel)

def cell3348 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 22, 25], ![18, 54, 66, 270, 306], 6544985/10^8, 213452608/10^8⟩
theorem cell3348_ok : cell3348.linearCheck = true ∨ cell3348.check = true :=
  Or.inr (by decide +kernel)

def cell3349 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 23, 23], ![18, 54, 66, 282, 282], 6544985/10^8, 219861537/10^8⟩
theorem cell3349_ok : cell3349.linearCheck = true ∨ cell3349.check = true :=
  Or.inr (by decide +kernel)

def cell3350 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 23, 24], ![18, 54, 66, 282, 294], 6544985/10^8, 210901018/10^8⟩
theorem cell3350_ok : cell3350.linearCheck = true ∨ cell3350.check = true :=
  Or.inl (by decide +kernel)

def cell3351 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 23, 25], ![18, 54, 66, 282, 306], 6544985/10^8, 203785930/10^8⟩
theorem cell3351_ok : cell3351.linearCheck = true ∨ cell3351.check = true :=
  Or.inl (by decide +kernel)

def cell3352 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 28, 30], ![18, 54, 66, 342, 366], 6544985/10^8, 207581622/10^8⟩
theorem cell3352_ok : cell3352.linearCheck = true ∨ cell3352.check = true :=
  Or.inl (by decide +kernel)

def cell3353 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 28, 31], ![18, 54, 66, 342, 378], 6544985/10^8, 217717600/10^8⟩
theorem cell3353_ok : cell3353.linearCheck = true ∨ cell3353.check = true :=
  Or.inr (by decide +kernel)

def cell3354 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 29, 30], ![18, 54, 66, 354, 366], 6544985/10^8, 215290940/10^8⟩
theorem cell3354_ok : cell3354.linearCheck = true ∨ cell3354.check = true :=
  Or.inr (by decide +kernel)

def cell3355 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 32, 33], ![18, 54, 66, 390, 402], 6544985/10^8, 283376643/10^8⟩
theorem cell3355_ok : cell3355.linearCheck = true ∨ cell3355.check = true :=
  Or.inl (by decide +kernel)

def cell3356 : QuadraticCell :=
  ⟨48, ![1, 4, 5, 33, 33], ![18, 54, 66, 402, 402], 6544985/10^8, 296101606/10^8⟩
theorem cell3356_ok : cell3356.linearCheck = true ∨ cell3356.check = true :=
  Or.inl (by decide +kernel)

def cell3357 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 20, 20], ![18, 54, 78, 246, 246], 6544985/10^8, 291776256/10^8⟩
theorem cell3357_ok : cell3357.linearCheck = true ∨ cell3357.check = true :=
  Or.inl (by decide +kernel)

def cell3358 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 20, 21], ![18, 54, 78, 246, 258], 6544985/10^8, 279025403/10^8⟩
theorem cell3358_ok : cell3358.linearCheck = true ∨ cell3358.check = true :=
  Or.inl (by decide +kernel)

def cell3359 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 22, 24], ![18, 54, 78, 270, 294], 6544985/10^8, 221200257/10^8⟩
theorem cell3359_ok : cell3359.linearCheck = true ∨ cell3359.check = true :=
  Or.inr (by decide +kernel)

def cell3360 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 22, 25], ![18, 54, 78, 270, 306], 6544985/10^8, 213018741/10^8⟩
theorem cell3360_ok : cell3360.linearCheck = true ∨ cell3360.check = true :=
  Or.inr (by decide +kernel)

def cell3361 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 23, 23], ![18, 54, 78, 282, 282], 6544985/10^8, 220134522/10^8⟩
theorem cell3361_ok : cell3361.linearCheck = true ∨ cell3361.check = true :=
  Or.inr (by decide +kernel)

def cell3362 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 23, 24], ![18, 54, 78, 282, 294], 6544985/10^8, 210611908/10^8⟩
theorem cell3362_ok : cell3362.linearCheck = true ∨ cell3362.check = true :=
  Or.inl (by decide +kernel)

def cell3363 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 23, 25], ![18, 54, 78, 282, 306], 6544985/10^8, 202818519/10^8⟩
theorem cell3363_ok : cell3363.linearCheck = true ∨ cell3363.check = true :=
  Or.inl (by decide +kernel)

def cell3364 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 30, 30], ![18, 54, 78, 366, 366], 6544985/10^8, 215290940/10^8⟩
theorem cell3364_ok : cell3364.linearCheck = true ∨ cell3364.check = true :=
  Or.inr (by decide +kernel)

def cell3365 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 32, 34], ![18, 54, 78, 390, 414], 6544985/10^8, 285894315/10^8⟩
theorem cell3365_ok : cell3365.linearCheck = true ∨ cell3365.check = true :=
  Or.inl (by decide +kernel)

def cell3366 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 32, 35], ![18, 54, 78, 390, 426], 6544985/10^8, 298974938/10^8⟩
theorem cell3366_ok : cell3366.linearCheck = true ∨ cell3366.check = true :=
  Or.inl (by decide +kernel)

def cell3367 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 33, 33], ![18, 54, 78, 402, 402], 6544985/10^8, 285566620/10^8⟩
theorem cell3367_ok : cell3367.linearCheck = true ∨ cell3367.check = true :=
  Or.inl (by decide +kernel)

def cell3368 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 33, 34], ![18, 54, 78, 402, 414], 6544985/10^8, 298550699/10^8⟩
theorem cell3368_ok : cell3368.linearCheck = true ∨ cell3368.check = true :=
  Or.inl (by decide +kernel)

def cell3369 : QuadraticCell :=
  ⟨48, ![1, 4, 6, 33, 35], ![18, 54, 78, 402, 426], 6544985/10^8, 311630421/10^8⟩
theorem cell3369_ok : cell3369.linearCheck = true ∨ cell3369.check = true :=
  Or.inl (by decide +kernel)

def cell3370 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 20, 20], ![18, 54, 90, 246, 246], 6544985/10^8, 292615325/10^8⟩
theorem cell3370_ok : cell3370.linearCheck = true ∨ cell3370.check = true :=
  Or.inl (by decide +kernel)

def cell3371 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 20, 21], ![18, 54, 90, 246, 258], 6544985/10^8, 279744439/10^8⟩
theorem cell3371_ok : cell3371.linearCheck = true ∨ cell3371.check = true :=
  Or.inl (by decide +kernel)

def cell3372 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 22, 24], ![18, 54, 90, 270, 294], 6544985/10^8, 220457304/10^8⟩
theorem cell3372_ok : cell3372.linearCheck = true ∨ cell3372.check = true :=
  Or.inr (by decide +kernel)

def cell3373 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 22, 25], ![18, 54, 90, 270, 306], 6544985/10^8, 211676351/10^8⟩
theorem cell3373_ok : cell3373.linearCheck = true ∨ cell3373.check = true :=
  Or.inl (by decide +kernel)

def cell3374 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 23, 23], ![18, 54, 90, 282, 282], 6544985/10^8, 219472768/10^8⟩
theorem cell3374_ok : cell3374.linearCheck = true ∨ cell3374.check = true :=
  Or.inr (by decide +kernel)

def cell3375 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 23, 24], ![18, 54, 90, 282, 294], 6544985/10^8, 209423357/10^8⟩
theorem cell3375_ok : cell3375.linearCheck = true ∨ cell3375.check = true :=
  Or.inl (by decide +kernel)

def cell3376 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 23, 25], ![18, 54, 90, 282, 306], 6544985/10^8, 200982940/10^8⟩
theorem cell3376_ok : cell3376.linearCheck = true ∨ cell3376.check = true :=
  Or.inl (by decide +kernel)

def cell3377 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 30, 30], ![18, 54, 90, 366, 366], 6544985/10^8, 205063466/10^8⟩
theorem cell3377_ok : cell3377.linearCheck = true ∨ cell3377.check = true :=
  Or.inl (by decide +kernel)

def cell3378 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 30, 31], ![18, 54, 90, 366, 378], 6544985/10^8, 215290940/10^8⟩
theorem cell3378_ok : cell3378.linearCheck = true ∨ cell3378.check = true :=
  Or.inr (by decide +kernel)

def cell3379 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 32, 34], ![18, 54, 90, 390, 414], 6544985/10^8, 274639267/10^8⟩
theorem cell3379_ok : cell3379.linearCheck = true ∨ cell3379.check = true :=
  Or.inr (by decide +kernel)

def cell3380 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 32, 35], ![18, 54, 90, 390, 426], 6544985/10^8, 287716566/10^8⟩
theorem cell3380_ok : cell3380.linearCheck = true ∨ cell3380.check = true :=
  Or.inl (by decide +kernel)

def cell3381 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 33, 34], ![18, 54, 90, 402, 414], 6544985/10^8, 287216195/10^8⟩
theorem cell3381_ok : cell3381.linearCheck = true ∨ cell3381.check = true :=
  Or.inl (by decide +kernel)

def cell3382 : QuadraticCell :=
  ⟨48, ![1, 4, 7, 33, 35], ![18, 54, 90, 402, 426], 6544985/10^8, 300296159/10^8⟩
theorem cell3382_ok : cell3382.linearCheck = true ∨ cell3382.check = true :=
  Or.inl (by decide +kernel)

def cell3383 : QuadraticCell :=
  ⟨48, ![1, 4, 8, 20, 20], ![18, 54, 102, 246, 246], 6544985/10^8, 292327138/10^8⟩
theorem cell3383_ok : cell3383.linearCheck = true ∨ cell3383.check = true :=
  Or.inl (by decide +kernel)

def cell3384 : QuadraticCell :=
  ⟨48, ![1, 4, 8, 20, 21], ![18, 54, 102, 246, 258], 6544985/10^8, 279363046/10^8⟩
theorem cell3384_ok : cell3384.linearCheck = true ∨ cell3384.check = true :=
  Or.inl (by decide +kernel)

def cell3385 : QuadraticCell :=
  ⟨48, ![1, 4, 8, 23, 23], ![18, 54, 102, 282, 282], 6544985/10^8, 217879183/10^8⟩
theorem cell3385_ok : cell3385.linearCheck = true ∨ cell3385.check = true :=
  Or.inr (by decide +kernel)

def cell3386 : QuadraticCell :=
  ⟨48, ![1, 4, 8, 30, 32], ![18, 54, 102, 366, 390], 6544985/10^8, 215290940/10^8⟩
theorem cell3386_ok : cell3386.linearCheck = true ∨ cell3386.check = true :=
  Or.inr (by decide +kernel)

def cell3387 : QuadraticCell :=
  ⟨48, ![1, 4, 8, 32, 35], ![18, 54, 102, 390, 426], 6544985/10^8, 275795244/10^8⟩
theorem cell3387_ok : cell3387.linearCheck = true ∨ cell3387.check = true :=
  Or.inr (by decide +kernel)

def cell3388 : QuadraticCell :=
  ⟨48, ![1, 4, 8, 33, 34], ![18, 54, 102, 402, 414], 6544985/10^8, 275231204/10^8⟩
theorem cell3388_ok : cell3388.linearCheck = true ∨ cell3388.check = true :=
  Or.inr (by decide +kernel)

def cell3389 : QuadraticCell :=
  ⟨48, ![1, 4, 8, 33, 35], ![18, 54, 102, 402, 426], 6544985/10^8, 288306606/10^8⟩
theorem cell3389_ok : cell3389.linearCheck = true ∨ cell3389.check = true :=
  Or.inl (by decide +kernel)

def cell3390 : QuadraticCell :=
  ⟨48, ![1, 4, 8, 34, 34], ![18, 54, 102, 414, 414], 6544985/10^8, 288152642/10^8⟩
theorem cell3390_ok : cell3390.linearCheck = true ∨ cell3390.check = true :=
  Or.inl (by decide +kernel)

def cell3391 : QuadraticCell :=
  ⟨48, ![1, 4, 8, 34, 35], ![18, 54, 102, 414, 426], 6544985/10^8, 301230321/10^8⟩
theorem cell3391_ok : cell3391.linearCheck = true ∨ cell3391.check = true :=
  Or.inl (by decide +kernel)

def cell3392 : QuadraticCell :=
  ⟨48, ![1, 4, 8, 35, 35], ![18, 54, 102, 426, 426], 6544985/10^8, 314308246/10^8⟩
theorem cell3392_ok : cell3392.linearCheck = true ∨ cell3392.check = true :=
  Or.inl (by decide +kernel)

def cell3393 : QuadraticCell :=
  ⟨48, ![1, 4, 9, 20, 20], ![18, 54, 114, 246, 246], 6544985/10^8, 290913302/10^8⟩
theorem cell3393_ok : cell3393.linearCheck = true ∨ cell3393.check = true :=
  Or.inl (by decide +kernel)

def cell3394 : QuadraticCell :=
  ⟨48, ![1, 4, 9, 20, 21], ![18, 54, 114, 246, 258], 6544985/10^8, 277883258/10^8⟩
theorem cell3394_ok : cell3394.linearCheck = true ∨ cell3394.check = true :=
  Or.inl (by decide +kernel)

def cell3395 : QuadraticCell :=
  ⟨48, ![1, 4, 9, 23, 23], ![18, 54, 114, 282, 282], 6544985/10^8, 215360766/10^8⟩
theorem cell3395_ok : cell3395.linearCheck = true ∨ cell3395.check = true :=
  Or.inr (by decide +kernel)

def cell3396 : QuadraticCell :=
  ⟨48, ![1, 4, 9, 30, 32], ![18, 54, 114, 366, 390], 6544985/10^8, 203264761/10^8⟩
theorem cell3396_ok : cell3396.linearCheck = true ∨ cell3396.check = true :=
  Or.inl (by decide +kernel)

def cell3397 : QuadraticCell :=
  ⟨48, ![1, 4, 9, 30, 33], ![18, 54, 114, 366, 402], 6544985/10^8, 215290940/10^8⟩
theorem cell3397_ok : cell3397.linearCheck = true ∨ cell3397.check = true :=
  Or.inr (by decide +kernel)

def cell3398 : QuadraticCell :=
  ⟨48, ![1, 4, 9, 31, 32], ![18, 54, 114, 378, 390], 6544985/10^8, 213605681/10^8⟩
theorem cell3398_ok : cell3398.linearCheck = true ∨ cell3398.check = true :=
  Or.inr (by decide +kernel)

def cell3399 : QuadraticCell :=
  ⟨48, ![1, 4, 9, 33, 35], ![18, 54, 114, 402, 426], 6544985/10^8, 275795244/10^8⟩
theorem cell3399_ok : cell3399.linearCheck = true ∨ cell3399.check = true :=
  Or.inr (by decide +kernel)

def cell3400 : QuadraticCell :=
  ⟨48, ![1, 4, 9, 34, 34], ![18, 54, 114, 414, 414], 6544985/10^8, 275618449/10^8⟩
theorem cell3400_ok : cell3400.linearCheck = true ∨ cell3400.check = true :=
  Or.inr (by decide +kernel)

def cell3401 : QuadraticCell :=
  ⟨48, ![1, 4, 9, 34, 35], ![18, 54, 114, 414, 426], 6544985/10^8, 288691437/10^8⟩
theorem cell3401_ok : cell3401.linearCheck = true ∨ cell3401.check = true :=
  Or.inl (by decide +kernel)

def cell3402 : QuadraticCell :=
  ⟨48, ![1, 4, 9, 35, 35], ![18, 54, 114, 426, 426], 6544985/10^8, 301765087/10^8⟩
theorem cell3402_ok : cell3402.linearCheck = true ∨ cell3402.check = true :=
  Or.inl (by decide +kernel)

def cell3403 : QuadraticCell :=
  ⟨48, ![1, 4, 12, 16, 36], ![18, 54, 150, 198, 438], 6544985/10^8, 275604092/10^8⟩
theorem cell3403_ok : cell3403.linearCheck = true ∨ cell3403.check = true :=
  Or.inr (by decide +kernel)

def cell3404 : QuadraticCell :=
  ⟨48, ![1, 4, 12, 16, 37], ![18, 54, 150, 198, 450], 6544985/10^8, 287266835/10^8⟩
theorem cell3404_ok : cell3404.linearCheck = true ∨ cell3404.check = true :=
  Or.inl (by decide +kernel)

def cell3405 : QuadraticCell :=
  ⟨48, ![1, 4, 12, 16, 38], ![18, 54, 150, 198, 462], 6544985/10^8, 299677300/10^8⟩
theorem cell3405_ok : cell3405.linearCheck = true ∨ cell3405.check = true :=
  Or.inl (by decide +kernel)

def cell3406 : QuadraticCell :=
  ⟨48, ![1, 4, 12, 16, 39], ![18, 54, 150, 198, 474], 6544985/10^8, 312547160/10^8⟩
theorem cell3406_ok : cell3406.linearCheck = true ∨ cell3406.check = true :=
  Or.inl (by decide +kernel)

def cell3407 : QuadraticCell :=
  ⟨48, ![1, 4, 12, 17, 37], ![18, 54, 150, 210, 450], 6544985/10^8, 274214348/10^8⟩
theorem cell3407_ok : cell3407.linearCheck = true ∨ cell3407.check = true :=
  Or.inr (by decide +kernel)

def cell3408 : QuadraticCell :=
  ⟨48, ![1, 4, 12, 17, 38], ![18, 54, 150, 210, 462], 6544985/10^8, 286638451/10^8⟩
theorem cell3408_ok : cell3408.linearCheck = true ∨ cell3408.check = true :=
  Or.inl (by decide +kernel)

def cell3409 : QuadraticCell :=
  ⟨48, ![1, 4, 12, 17, 39], ![18, 54, 150, 210, 474], 6544985/10^8, 299516777/10^8⟩
theorem cell3409_ok : cell3409.linearCheck = true ∨ cell3409.check = true :=
  Or.inl (by decide +kernel)

def cell3410 : QuadraticCell :=
  ⟨48, ![1, 4, 13, 16, 37], ![18, 54, 162, 198, 450], 6544985/10^8, 275604092/10^8⟩
theorem cell3410_ok : cell3410.linearCheck = true ∨ cell3410.check = true :=
  Or.inr (by decide +kernel)

def cell3411 : QuadraticCell :=
  ⟨48, ![1, 4, 13, 16, 38], ![18, 54, 162, 198, 462], 6544985/10^8, 287928093/10^8⟩
theorem cell3411_ok : cell3411.linearCheck = true ∨ cell3411.check = true :=
  Or.inl (by decide +kernel)

def cell3412 : QuadraticCell :=
  ⟨48, ![1, 4, 13, 16, 39], ![18, 54, 162, 198, 474], 6544985/10^8, 300751202/10^8⟩
theorem cell3412_ok : cell3412.linearCheck = true ∨ cell3412.check = true :=
  Or.inl (by decide +kernel)

def cell3413 : QuadraticCell :=
  ⟨48, ![1, 4, 13, 17, 38], ![18, 54, 162, 210, 462], 6544985/10^8, 274870994/10^8⟩
theorem cell3413_ok : cell3413.linearCheck = true ∨ cell3413.check = true :=
  Or.inr (by decide +kernel)

def cell3414 : QuadraticCell :=
  ⟨48, ![1, 4, 13, 17, 39], ![18, 54, 162, 210, 474], 6544985/10^8, 287701610/10^8⟩
theorem cell3414_ok : cell3414.linearCheck = true ∨ cell3414.check = true :=
  Or.inl (by decide +kernel)

def cell3415 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 14, 36], ![18, 54, 174, 174, 438], 6544985/10^8, 277592020/10^8⟩
theorem cell3415_ok : cell3415.linearCheck = true ∨ cell3415.check = true :=
  Or.inr (by decide +kernel)

def cell3416 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 14, 37], ![18, 54, 174, 174, 450], 6544985/10^8, 289114453/10^8⟩
theorem cell3416_ok : cell3416.linearCheck = true ∨ cell3416.check = true :=
  Or.inl (by decide +kernel)

def cell3417 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 14, 38], ![18, 54, 174, 174, 462], 6544985/10^8, 301429521/10^8⟩
theorem cell3417_ok : cell3417.linearCheck = true ∨ cell3417.check = true :=
  Or.inl (by decide +kernel)

def cell3418 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 14, 39], ![18, 54, 174, 174, 474], 6544985/10^8, 314246177/10^8⟩
theorem cell3418_ok : cell3418.linearCheck = true ∨ cell3418.check = true :=
  Or.inl (by decide +kernel)

def cell3419 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 15, 37], ![18, 54, 174, 186, 450], 6544985/10^8, 276365241/10^8⟩
theorem cell3419_ok : cell3419.linearCheck = true ∨ cell3419.check = true :=
  Or.inr (by decide +kernel)

def cell3420 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 15, 38], ![18, 54, 174, 186, 462], 6544985/10^8, 288636549/10^8⟩
theorem cell3420_ok : cell3420.linearCheck = true ∨ cell3420.check = true :=
  Or.inl (by decide +kernel)

def cell3421 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 15, 39], ![18, 54, 174, 186, 474], 6544985/10^8, 301429521/10^8⟩
theorem cell3421_ok : cell3421.linearCheck = true ∨ cell3421.check = true :=
  Or.inl (by decide +kernel)

def cell3422 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 16, 38], ![18, 54, 174, 198, 462], 6544985/10^8, 275604092/10^8⟩
theorem cell3422_ok : cell3422.linearCheck = true ∨ cell3422.check = true :=
  Or.inr (by decide +kernel)

def cell3423 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 16, 39], ![18, 54, 174, 198, 474], 6544985/10^8, 288386955/10^8⟩
theorem cell3423_ok : cell3423.linearCheck = true ∨ cell3423.check = true :=
  Or.inl (by decide +kernel)

def cell3424 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 16, 40], ![18, 54, 174, 198, 486], 6544985/10^8, 301429521/10^8⟩
theorem cell3424_ok : cell3424.linearCheck = true ∨ cell3424.check = true :=
  Or.inl (by decide +kernel)

def cell3425 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 16, 41], ![18, 54, 174, 198, 498], 6544985/10^8, 314490305/10^8⟩
theorem cell3425_ok : cell3425.linearCheck = true ∨ cell3425.check = true :=
  Or.inl (by decide +kernel)

def cell3426 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 17, 34], ![18, 54, 174, 210, 414], 6544985/10^8, 219878510/10^8⟩
theorem cell3426_ok : cell3426.linearCheck = true ∨ cell3426.check = true :=
  Or.inr (by decide +kernel)

def cell3427 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 17, 39], ![18, 54, 174, 210, 474], 6544985/10^8, 275325487/10^8⟩
theorem cell3427_ok : cell3427.linearCheck = true ∨ cell3427.check = true :=
  Or.inr (by decide +kernel)

def cell3428 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 17, 40], ![18, 54, 174, 210, 486], 6544985/10^8, 288370536/10^8⟩
theorem cell3428_ok : cell3428.linearCheck = true ∨ cell3428.check = true :=
  Or.inl (by decide +kernel)

def cell3429 : QuadraticCell :=
  ⟨48, ![1, 4, 14, 17, 41], ![18, 54, 174, 210, 498], 6544985/10^8, 301429521/10^8⟩
theorem cell3429_ok : cell3429.linearCheck = true ∨ cell3429.check = true :=
  Or.inl (by decide +kernel)

def cell3430 : QuadraticCell :=
  ⟨48, ![1, 4, 15, 15, 38], ![18, 54, 186, 186, 462], 6544985/10^8, 275870558/10^8⟩
theorem cell3430_ok : cell3430.linearCheck = true ∨ cell3430.check = true :=
  Or.inr (by decide +kernel)

def cell3431 : QuadraticCell :=
  ⟨48, ![1, 4, 15, 15, 39], ![18, 54, 186, 186, 474], 6544985/10^8, 288636549/10^8⟩
theorem cell3431_ok : cell3431.linearCheck = true ∨ cell3431.check = true :=
  Or.inl (by decide +kernel)

def cell3432 : QuadraticCell :=
  ⟨48, ![1, 4, 15, 16, 34], ![18, 54, 186, 198, 414], 6544985/10^8, 220608405/10^8⟩
theorem cell3432_ok : cell3432.linearCheck = true ∨ cell3432.check = true :=
  Or.inr (by decide +kernel)

def cell3433 : QuadraticCell :=
  ⟨48, ![1, 4, 15, 16, 39], ![18, 54, 186, 198, 474], 6544985/10^8, 275604092/10^8⟩
theorem cell3433_ok : cell3433.linearCheck = true ∨ cell3433.check = true :=
  Or.inr (by decide +kernel)

def cell3434 : QuadraticCell :=
  ⟨48, ![1, 4, 15, 16, 40], ![18, 54, 186, 198, 486], 6544985/10^8, 288636549/10^8⟩
theorem cell3434_ok : cell3434.linearCheck = true ∨ cell3434.check = true :=
  Or.inl (by decide +kernel)

def cell3435 : QuadraticCell :=
  ⟨48, ![1, 4, 15, 16, 41], ![18, 54, 186, 198, 498], 6544985/10^8, 301703345/10^8⟩
theorem cell3435_ok : cell3435.linearCheck = true ∨ cell3435.check = true :=
  Or.inl (by decide +kernel)

def cell3436 : QuadraticCell :=
  ⟨48, ![1, 4, 15, 17, 34], ![18, 54, 186, 210, 414], 6544985/10^8, 207586676/10^8⟩
theorem cell3436_ok : cell3436.linearCheck = true ∨ cell3436.check = true :=
  Or.inl (by decide +kernel)

def cell3437 : QuadraticCell :=
  ⟨48, ![1, 4, 15, 17, 35], ![18, 54, 186, 210, 426], 6544985/10^8, 216124543/10^8⟩
theorem cell3437_ok : cell3437.linearCheck = true ∨ cell3437.check = true :=
  Or.inr (by decide +kernel)

def cell3438 : QuadraticCell :=
  ⟨48, ![1, 4, 15, 17, 40], ![18, 54, 186, 210, 486], 6544985/10^8, 275571066/10^8⟩
theorem cell3438_ok : cell3438.linearCheck = true ∨ cell3438.check = true :=
  Or.inr (by decide +kernel)

def cell3439 : QuadraticCell :=
  ⟨48, ![1, 4, 15, 17, 41], ![18, 54, 186, 210, 498], 6544985/10^8, 288636549/10^8⟩
theorem cell3439_ok : cell3439.linearCheck = true ∨ cell3439.check = true :=
  Or.inl (by decide +kernel)

def cell3440 : QuadraticCell :=
  ⟨48, ![1, 4, 16, 16, 34], ![18, 54, 198, 198, 414], 6544985/10^8, 207871739/10^8⟩
theorem cell3440_ok : cell3440.linearCheck = true ∨ cell3440.check = true :=
  Or.inl (by decide +kernel)

def cell3441 : QuadraticCell :=
  ⟨48, ![1, 4, 16, 16, 35], ![18, 54, 198, 198, 426], 6544985/10^8, 216330156/10^8⟩
theorem cell3441_ok : cell3441.linearCheck = true ∨ cell3441.check = true :=
  Or.inr (by decide +kernel)

def cell3442 : QuadraticCell :=
  ⟨48, ![1, 4, 16, 16, 40], ![18, 54, 198, 198, 486], 6544985/10^8, 275604092/10^8⟩
theorem cell3442_ok : cell3442.linearCheck = true ∨ cell3442.check = true :=
  Or.inr (by decide +kernel)

def cell3443 : QuadraticCell :=
  ⟨48, ![1, 4, 16, 16, 41], ![18, 54, 198, 198, 498], 6544985/10^8, 288673151/10^8⟩
theorem cell3443_ok : cell3443.linearCheck = true ∨ cell3443.check = true :=
  Or.inl (by decide +kernel)

def cell3444 : QuadraticCell :=
  ⟨48, ![1, 4, 16, 17, 34], ![18, 54, 198, 210, 414], 6544985/10^8, 194869437/10^8⟩
theorem cell3444_ok : cell3444.linearCheck = true ∨ cell3444.check = true :=
  Or.inl (by decide +kernel)

def cell3445 : QuadraticCell :=
  ⟨48, ![1, 4, 16, 17, 35], ![18, 54, 198, 210, 426], 6544985/10^8, 203273702/10^8⟩
theorem cell3445_ok : cell3445.linearCheck = true ∨ cell3445.check = true :=
  Or.inl (by decide +kernel)

def cell3446 : QuadraticCell :=
  ⟨48, ![1, 4, 16, 17, 36], ![18, 54, 198, 210, 438], 6544985/10^8, 213305031/10^8⟩
theorem cell3446_ok : cell3446.linearCheck = true ∨ cell3446.check = true :=
  Or.inr (by decide +kernel)

def cell3447 : QuadraticCell :=
  ⟨48, ![1, 4, 16, 17, 41], ![18, 54, 198, 210, 498], 6544985/10^8, 275604092/10^8⟩
theorem cell3447_ok : cell3447.linearCheck = true ∨ cell3447.check = true :=
  Or.inr (by decide +kernel)

def cell3448 : QuadraticCell :=
  ⟨48, ![1, 4, 16, 19, 38], ![18, 54, 198, 234, 462], 6544985/10^8, 211393847/10^8⟩
theorem cell3448_ok : cell3448.linearCheck = true ∨ cell3448.check = true :=
  Or.inl (by decide +kernel)

def cell3449 : QuadraticCell :=
  ⟨48, ![1, 4, 17, 17, 34], ![18, 54, 210, 210, 414], 6544985/10^8, 181878367/10^8⟩
theorem cell3449_ok : cell3449.linearCheck = true ∨ cell3449.check = true :=
  Or.inl (by decide +kernel)

def cell3450 : QuadraticCell :=
  ⟨48, ![1, 4, 17, 17, 35], ![18, 54, 210, 210, 426], 6544985/10^8, 190220569/10^8⟩
theorem cell3450_ok : cell3450.linearCheck = true ∨ cell3450.check = true :=
  Or.inl (by decide +kernel)

def cell3451 : QuadraticCell :=
  ⟨48, ![1, 4, 17, 17, 36], ![18, 54, 210, 210, 438], 6544985/10^8, 200227903/10^8⟩
theorem cell3451_ok : cell3451.linearCheck = true ∨ cell3451.check = true :=
  Or.inl (by decide +kernel)

def cell3452 : QuadraticCell :=
  ⟨48, ![1, 4, 17, 17, 37], ![18, 54, 210, 210, 450], 6544985/10^8, 211506335/10^8⟩
theorem cell3452_ok : cell3452.linearCheck = true ∨ cell3452.check = true :=
  Or.inl (by decide +kernel)

def cell3453 : QuadraticCell :=
  ⟨48, ![1, 4, 17, 18, 38], ![18, 54, 210, 222, 462], 6544985/10^8, 210785610/10^8⟩
theorem cell3453_ok : cell3453.linearCheck = true ∨ cell3453.check = true :=
  Or.inl (by decide +kernel)

def cell3454 : QuadraticCell :=
  ⟨48, ![1, 4, 17, 19, 38], ![18, 54, 210, 234, 462], 6544985/10^8, 198335179/10^8⟩
theorem cell3454_ok : cell3454.linearCheck = true ∨ cell3454.check = true :=
  Or.inl (by decide +kernel)

def cell3455 : QuadraticCell :=
  ⟨48, ![1, 4, 17, 19, 39], ![18, 54, 210, 234, 474], 6544985/10^8, 211166225/10^8⟩
theorem cell3455_ok : cell3455.linearCheck = true ∨ cell3455.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell3072, cell3073, cell3074, cell3075, cell3076, cell3077, cell3078, cell3079, cell3080, cell3081, cell3082, cell3083]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3072_ok
  · exact cell3073_ok
  · exact cell3074_ok
  · exact cell3075_ok
  · exact cell3076_ok
  · exact cell3077_ok
  · exact cell3078_ok
  · exact cell3079_ok
  · exact cell3080_ok
  · exact cell3081_ok
  · exact cell3082_ok
  · exact cell3083_ok

def part1 : List QuadraticCell := [cell3084, cell3085, cell3086, cell3087, cell3088, cell3089, cell3090, cell3091, cell3092, cell3093, cell3094, cell3095]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3084_ok
  · exact cell3085_ok
  · exact cell3086_ok
  · exact cell3087_ok
  · exact cell3088_ok
  · exact cell3089_ok
  · exact cell3090_ok
  · exact cell3091_ok
  · exact cell3092_ok
  · exact cell3093_ok
  · exact cell3094_ok
  · exact cell3095_ok

def part2 : List QuadraticCell := [cell3096, cell3097, cell3098, cell3099, cell3100, cell3101, cell3102, cell3103, cell3104, cell3105, cell3106, cell3107]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3096_ok
  · exact cell3097_ok
  · exact cell3098_ok
  · exact cell3099_ok
  · exact cell3100_ok
  · exact cell3101_ok
  · exact cell3102_ok
  · exact cell3103_ok
  · exact cell3104_ok
  · exact cell3105_ok
  · exact cell3106_ok
  · exact cell3107_ok

def part3 : List QuadraticCell := [cell3108, cell3109, cell3110, cell3111, cell3112, cell3113, cell3114, cell3115, cell3116, cell3117, cell3118, cell3119]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3108_ok
  · exact cell3109_ok
  · exact cell3110_ok
  · exact cell3111_ok
  · exact cell3112_ok
  · exact cell3113_ok
  · exact cell3114_ok
  · exact cell3115_ok
  · exact cell3116_ok
  · exact cell3117_ok
  · exact cell3118_ok
  · exact cell3119_ok

def part4 : List QuadraticCell := [cell3120, cell3121, cell3122, cell3123, cell3124, cell3125, cell3126, cell3127, cell3128, cell3129, cell3130, cell3131]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3120_ok
  · exact cell3121_ok
  · exact cell3122_ok
  · exact cell3123_ok
  · exact cell3124_ok
  · exact cell3125_ok
  · exact cell3126_ok
  · exact cell3127_ok
  · exact cell3128_ok
  · exact cell3129_ok
  · exact cell3130_ok
  · exact cell3131_ok

def part5 : List QuadraticCell := [cell3132, cell3133, cell3134, cell3135, cell3136, cell3137, cell3138, cell3139, cell3140, cell3141, cell3142, cell3143]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3132_ok
  · exact cell3133_ok
  · exact cell3134_ok
  · exact cell3135_ok
  · exact cell3136_ok
  · exact cell3137_ok
  · exact cell3138_ok
  · exact cell3139_ok
  · exact cell3140_ok
  · exact cell3141_ok
  · exact cell3142_ok
  · exact cell3143_ok

def part6 : List QuadraticCell := [cell3144, cell3145, cell3146, cell3147, cell3148, cell3149, cell3150, cell3151, cell3152, cell3153, cell3154, cell3155]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3144_ok
  · exact cell3145_ok
  · exact cell3146_ok
  · exact cell3147_ok
  · exact cell3148_ok
  · exact cell3149_ok
  · exact cell3150_ok
  · exact cell3151_ok
  · exact cell3152_ok
  · exact cell3153_ok
  · exact cell3154_ok
  · exact cell3155_ok

def part7 : List QuadraticCell := [cell3156, cell3157, cell3158, cell3159, cell3160, cell3161, cell3162, cell3163, cell3164, cell3165, cell3166, cell3167]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3156_ok
  · exact cell3157_ok
  · exact cell3158_ok
  · exact cell3159_ok
  · exact cell3160_ok
  · exact cell3161_ok
  · exact cell3162_ok
  · exact cell3163_ok
  · exact cell3164_ok
  · exact cell3165_ok
  · exact cell3166_ok
  · exact cell3167_ok

def part8 : List QuadraticCell := [cell3168, cell3169, cell3170, cell3171, cell3172, cell3173, cell3174, cell3175, cell3176, cell3177, cell3178, cell3179]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3168_ok
  · exact cell3169_ok
  · exact cell3170_ok
  · exact cell3171_ok
  · exact cell3172_ok
  · exact cell3173_ok
  · exact cell3174_ok
  · exact cell3175_ok
  · exact cell3176_ok
  · exact cell3177_ok
  · exact cell3178_ok
  · exact cell3179_ok

def part9 : List QuadraticCell := [cell3180, cell3181, cell3182, cell3183, cell3184, cell3185, cell3186, cell3187, cell3188, cell3189, cell3190, cell3191]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3180_ok
  · exact cell3181_ok
  · exact cell3182_ok
  · exact cell3183_ok
  · exact cell3184_ok
  · exact cell3185_ok
  · exact cell3186_ok
  · exact cell3187_ok
  · exact cell3188_ok
  · exact cell3189_ok
  · exact cell3190_ok
  · exact cell3191_ok

def part10 : List QuadraticCell := [cell3192, cell3193, cell3194, cell3195, cell3196, cell3197, cell3198, cell3199, cell3200, cell3201, cell3202, cell3203]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3192_ok
  · exact cell3193_ok
  · exact cell3194_ok
  · exact cell3195_ok
  · exact cell3196_ok
  · exact cell3197_ok
  · exact cell3198_ok
  · exact cell3199_ok
  · exact cell3200_ok
  · exact cell3201_ok
  · exact cell3202_ok
  · exact cell3203_ok

def part11 : List QuadraticCell := [cell3204, cell3205, cell3206, cell3207, cell3208, cell3209, cell3210, cell3211, cell3212, cell3213, cell3214, cell3215]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3204_ok
  · exact cell3205_ok
  · exact cell3206_ok
  · exact cell3207_ok
  · exact cell3208_ok
  · exact cell3209_ok
  · exact cell3210_ok
  · exact cell3211_ok
  · exact cell3212_ok
  · exact cell3213_ok
  · exact cell3214_ok
  · exact cell3215_ok

def part12 : List QuadraticCell := [cell3216, cell3217, cell3218, cell3219, cell3220, cell3221, cell3222, cell3223, cell3224, cell3225, cell3226, cell3227]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3216_ok
  · exact cell3217_ok
  · exact cell3218_ok
  · exact cell3219_ok
  · exact cell3220_ok
  · exact cell3221_ok
  · exact cell3222_ok
  · exact cell3223_ok
  · exact cell3224_ok
  · exact cell3225_ok
  · exact cell3226_ok
  · exact cell3227_ok

def part13 : List QuadraticCell := [cell3228, cell3229, cell3230, cell3231, cell3232, cell3233, cell3234, cell3235, cell3236, cell3237, cell3238, cell3239]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3228_ok
  · exact cell3229_ok
  · exact cell3230_ok
  · exact cell3231_ok
  · exact cell3232_ok
  · exact cell3233_ok
  · exact cell3234_ok
  · exact cell3235_ok
  · exact cell3236_ok
  · exact cell3237_ok
  · exact cell3238_ok
  · exact cell3239_ok

def part14 : List QuadraticCell := [cell3240, cell3241, cell3242, cell3243, cell3244, cell3245, cell3246, cell3247, cell3248, cell3249, cell3250, cell3251]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3240_ok
  · exact cell3241_ok
  · exact cell3242_ok
  · exact cell3243_ok
  · exact cell3244_ok
  · exact cell3245_ok
  · exact cell3246_ok
  · exact cell3247_ok
  · exact cell3248_ok
  · exact cell3249_ok
  · exact cell3250_ok
  · exact cell3251_ok

def part15 : List QuadraticCell := [cell3252, cell3253, cell3254, cell3255, cell3256, cell3257, cell3258, cell3259, cell3260, cell3261, cell3262, cell3263]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3252_ok
  · exact cell3253_ok
  · exact cell3254_ok
  · exact cell3255_ok
  · exact cell3256_ok
  · exact cell3257_ok
  · exact cell3258_ok
  · exact cell3259_ok
  · exact cell3260_ok
  · exact cell3261_ok
  · exact cell3262_ok
  · exact cell3263_ok

def part16 : List QuadraticCell := [cell3264, cell3265, cell3266, cell3267, cell3268, cell3269, cell3270, cell3271, cell3272, cell3273, cell3274, cell3275]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3264_ok
  · exact cell3265_ok
  · exact cell3266_ok
  · exact cell3267_ok
  · exact cell3268_ok
  · exact cell3269_ok
  · exact cell3270_ok
  · exact cell3271_ok
  · exact cell3272_ok
  · exact cell3273_ok
  · exact cell3274_ok
  · exact cell3275_ok

def part17 : List QuadraticCell := [cell3276, cell3277, cell3278, cell3279, cell3280, cell3281, cell3282, cell3283, cell3284, cell3285, cell3286, cell3287]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3276_ok
  · exact cell3277_ok
  · exact cell3278_ok
  · exact cell3279_ok
  · exact cell3280_ok
  · exact cell3281_ok
  · exact cell3282_ok
  · exact cell3283_ok
  · exact cell3284_ok
  · exact cell3285_ok
  · exact cell3286_ok
  · exact cell3287_ok

def part18 : List QuadraticCell := [cell3288, cell3289, cell3290, cell3291, cell3292, cell3293, cell3294, cell3295, cell3296, cell3297, cell3298, cell3299]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3288_ok
  · exact cell3289_ok
  · exact cell3290_ok
  · exact cell3291_ok
  · exact cell3292_ok
  · exact cell3293_ok
  · exact cell3294_ok
  · exact cell3295_ok
  · exact cell3296_ok
  · exact cell3297_ok
  · exact cell3298_ok
  · exact cell3299_ok

def part19 : List QuadraticCell := [cell3300, cell3301, cell3302, cell3303, cell3304, cell3305, cell3306, cell3307, cell3308, cell3309, cell3310, cell3311]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3300_ok
  · exact cell3301_ok
  · exact cell3302_ok
  · exact cell3303_ok
  · exact cell3304_ok
  · exact cell3305_ok
  · exact cell3306_ok
  · exact cell3307_ok
  · exact cell3308_ok
  · exact cell3309_ok
  · exact cell3310_ok
  · exact cell3311_ok

def part20 : List QuadraticCell := [cell3312, cell3313, cell3314, cell3315, cell3316, cell3317, cell3318, cell3319, cell3320, cell3321, cell3322, cell3323]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3312_ok
  · exact cell3313_ok
  · exact cell3314_ok
  · exact cell3315_ok
  · exact cell3316_ok
  · exact cell3317_ok
  · exact cell3318_ok
  · exact cell3319_ok
  · exact cell3320_ok
  · exact cell3321_ok
  · exact cell3322_ok
  · exact cell3323_ok

def part21 : List QuadraticCell := [cell3324, cell3325, cell3326, cell3327, cell3328, cell3329, cell3330, cell3331, cell3332, cell3333, cell3334, cell3335]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3324_ok
  · exact cell3325_ok
  · exact cell3326_ok
  · exact cell3327_ok
  · exact cell3328_ok
  · exact cell3329_ok
  · exact cell3330_ok
  · exact cell3331_ok
  · exact cell3332_ok
  · exact cell3333_ok
  · exact cell3334_ok
  · exact cell3335_ok

def part22 : List QuadraticCell := [cell3336, cell3337, cell3338, cell3339, cell3340, cell3341, cell3342, cell3343, cell3344, cell3345, cell3346, cell3347]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3336_ok
  · exact cell3337_ok
  · exact cell3338_ok
  · exact cell3339_ok
  · exact cell3340_ok
  · exact cell3341_ok
  · exact cell3342_ok
  · exact cell3343_ok
  · exact cell3344_ok
  · exact cell3345_ok
  · exact cell3346_ok
  · exact cell3347_ok

def part23 : List QuadraticCell := [cell3348, cell3349, cell3350, cell3351, cell3352, cell3353, cell3354, cell3355, cell3356, cell3357, cell3358, cell3359]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3348_ok
  · exact cell3349_ok
  · exact cell3350_ok
  · exact cell3351_ok
  · exact cell3352_ok
  · exact cell3353_ok
  · exact cell3354_ok
  · exact cell3355_ok
  · exact cell3356_ok
  · exact cell3357_ok
  · exact cell3358_ok
  · exact cell3359_ok

def part24 : List QuadraticCell := [cell3360, cell3361, cell3362, cell3363, cell3364, cell3365, cell3366, cell3367, cell3368, cell3369, cell3370, cell3371]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3360_ok
  · exact cell3361_ok
  · exact cell3362_ok
  · exact cell3363_ok
  · exact cell3364_ok
  · exact cell3365_ok
  · exact cell3366_ok
  · exact cell3367_ok
  · exact cell3368_ok
  · exact cell3369_ok
  · exact cell3370_ok
  · exact cell3371_ok

def part25 : List QuadraticCell := [cell3372, cell3373, cell3374, cell3375, cell3376, cell3377, cell3378, cell3379, cell3380, cell3381, cell3382, cell3383]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3372_ok
  · exact cell3373_ok
  · exact cell3374_ok
  · exact cell3375_ok
  · exact cell3376_ok
  · exact cell3377_ok
  · exact cell3378_ok
  · exact cell3379_ok
  · exact cell3380_ok
  · exact cell3381_ok
  · exact cell3382_ok
  · exact cell3383_ok

def part26 : List QuadraticCell := [cell3384, cell3385, cell3386, cell3387, cell3388, cell3389, cell3390, cell3391, cell3392, cell3393, cell3394, cell3395]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3384_ok
  · exact cell3385_ok
  · exact cell3386_ok
  · exact cell3387_ok
  · exact cell3388_ok
  · exact cell3389_ok
  · exact cell3390_ok
  · exact cell3391_ok
  · exact cell3392_ok
  · exact cell3393_ok
  · exact cell3394_ok
  · exact cell3395_ok

def part27 : List QuadraticCell := [cell3396, cell3397, cell3398, cell3399, cell3400, cell3401, cell3402, cell3403, cell3404, cell3405, cell3406, cell3407]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3396_ok
  · exact cell3397_ok
  · exact cell3398_ok
  · exact cell3399_ok
  · exact cell3400_ok
  · exact cell3401_ok
  · exact cell3402_ok
  · exact cell3403_ok
  · exact cell3404_ok
  · exact cell3405_ok
  · exact cell3406_ok
  · exact cell3407_ok

def part28 : List QuadraticCell := [cell3408, cell3409, cell3410, cell3411, cell3412, cell3413, cell3414, cell3415, cell3416, cell3417, cell3418, cell3419]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3408_ok
  · exact cell3409_ok
  · exact cell3410_ok
  · exact cell3411_ok
  · exact cell3412_ok
  · exact cell3413_ok
  · exact cell3414_ok
  · exact cell3415_ok
  · exact cell3416_ok
  · exact cell3417_ok
  · exact cell3418_ok
  · exact cell3419_ok

def part29 : List QuadraticCell := [cell3420, cell3421, cell3422, cell3423, cell3424, cell3425, cell3426, cell3427, cell3428, cell3429, cell3430, cell3431]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3420_ok
  · exact cell3421_ok
  · exact cell3422_ok
  · exact cell3423_ok
  · exact cell3424_ok
  · exact cell3425_ok
  · exact cell3426_ok
  · exact cell3427_ok
  · exact cell3428_ok
  · exact cell3429_ok
  · exact cell3430_ok
  · exact cell3431_ok

def part30 : List QuadraticCell := [cell3432, cell3433, cell3434, cell3435, cell3436, cell3437, cell3438, cell3439, cell3440, cell3441, cell3442, cell3443]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3432_ok
  · exact cell3433_ok
  · exact cell3434_ok
  · exact cell3435_ok
  · exact cell3436_ok
  · exact cell3437_ok
  · exact cell3438_ok
  · exact cell3439_ok
  · exact cell3440_ok
  · exact cell3441_ok
  · exact cell3442_ok
  · exact cell3443_ok

def part31 : List QuadraticCell := [cell3444, cell3445, cell3446, cell3447, cell3448, cell3449, cell3450, cell3451, cell3452, cell3453, cell3454, cell3455]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3444_ok
  · exact cell3445_ok
  · exact cell3446_ok
  · exact cell3447_ok
  · exact cell3448_ok
  · exact cell3449_ok
  · exact cell3450_ok
  · exact cell3451_ok
  · exact cell3452_ok
  · exact cell3453_ok
  · exact cell3454_ok
  · exact cell3455_ok

def groups : List (List QuadraticCell) := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, part31]
theorem all_physical (c : QuadraticCell) (h : c ∈ groups.flatten) (θ : Fin 5 → ℝ)
    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by
  apply c.physical_either _ θ hθ
  obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp h
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0_ok c hc
  · exact part1_ok c hc
  · exact part2_ok c hc
  · exact part3_ok c hc
  · exact part4_ok c hc
  · exact part5_ok c hc
  · exact part6_ok c hc
  · exact part7_ok c hc
  · exact part8_ok c hc
  · exact part9_ok c hc
  · exact part10_ok c hc
  · exact part11_ok c hc
  · exact part12_ok c hc
  · exact part13_ok c hc
  · exact part14_ok c hc
  · exact part15_ok c hc
  · exact part16_ok c hc
  · exact part17_ok c hc
  · exact part18_ok c hc
  · exact part19_ok c hc
  · exact part20_ok c hc
  · exact part21_ok c hc
  · exact part22_ok c hc
  · exact part23_ok c hc
  · exact part24_ok c hc
  · exact part25_ok c hc
  · exact part26_ok c hc
  · exact part27_ok c hc
  · exact part28_ok c hc
  · exact part29_ok c hc
  · exact part30_ok c hc
  · exact part31_ok c hc
run_cmd
  for ax in (← Lean.collectAxioms ``all_physical) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the physical profile batch: {ax}"
end Profiles48_3072_3456
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles48_3072_3456.all_physical
