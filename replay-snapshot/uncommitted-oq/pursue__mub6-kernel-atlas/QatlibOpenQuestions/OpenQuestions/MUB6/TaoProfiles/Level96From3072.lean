module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles96_3072_3456

def cell3072 : QuadraticCell :=
  ⟨96, ![2, 35, 35, 46, 47], ![15, 213, 213, 279, 285], 3272493/10^8, 222832221/10^8⟩
theorem cell3072_ok : cell3072.linearCheck = true ∨ cell3072.check = true :=
  Or.inl (by decide +kernel)

def cell3073 : QuadraticCell :=
  ⟨96, ![2, 35, 35, 47, 47], ![15, 213, 213, 285, 285], 3272493/10^8, 218002094/10^8⟩
theorem cell3073_ok : cell3073.linearCheck = true ∨ cell3073.check = true :=
  Or.inl (by decide +kernel)

def cell3074 : QuadraticCell :=
  ⟨96, ![2, 35, 35, 84, 86], ![15, 213, 213, 507, 519], 3272493/10^8, 219137111/10^8⟩
theorem cell3074_ok : cell3074.linearCheck = true ∨ cell3074.check = true :=
  Or.inl (by decide +kernel)

def cell3075 : QuadraticCell :=
  ⟨96, ![2, 35, 35, 84, 87], ![15, 213, 213, 507, 525], 3272493/10^8, 223660526/10^8⟩
theorem cell3075_ok : cell3075.linearCheck = true ∨ cell3075.check = true :=
  Or.inl (by decide +kernel)

def cell3076 : QuadraticCell :=
  ⟨96, ![2, 35, 35, 85, 86], ![15, 213, 213, 513, 519], 3272493/10^8, 224233210/10^8⟩
theorem cell3076_ok : cell3076.linearCheck = true ∨ cell3076.check = true :=
  Or.inl (by decide +kernel)

def cell3077 : QuadraticCell :=
  ⟨96, ![2, 35, 35, 85, 87], ![15, 213, 213, 513, 525], 3272493/10^8, 228841430/10^8⟩
theorem cell3077_ok : cell3077.linearCheck = true ∨ cell3077.check = true :=
  Or.inr (by decide +kernel)

def cell3078 : QuadraticCell :=
  ⟨96, ![2, 35, 35, 86, 86], ![15, 213, 213, 519, 519], 3272493/10^8, 229132453/10^8⟩
theorem cell3078_ok : cell3078.linearCheck = true ∨ cell3078.check = true :=
  Or.inr (by decide +kernel)

def cell3079 : QuadraticCell :=
  ⟨96, ![2, 42, 64, 64, 76], ![15, 255, 387, 387, 459], 3272493/10^8, 224129920/10^8⟩
theorem cell3079_ok : cell3079.linearCheck = true ∨ cell3079.check = true :=
  Or.inl (by decide +kernel)

def cell3080 : QuadraticCell :=
  ⟨96, ![2, 42, 64, 64, 77], ![15, 255, 387, 387, 465], 3272493/10^8, 223254753/10^8⟩
theorem cell3080_ok : cell3080.linearCheck = true ∨ cell3080.check = true :=
  Or.inl (by decide +kernel)

def cell3081 : QuadraticCell :=
  ⟨96, ![2, 42, 64, 65, 76], ![15, 255, 387, 393, 459], 3272493/10^8, 228081602/10^8⟩
theorem cell3081_ok : cell3081.linearCheck = true ∨ cell3081.check = true :=
  Or.inl (by decide +kernel)

def cell3082 : QuadraticCell :=
  ⟨96, ![2, 42, 64, 65, 77], ![15, 255, 387, 393, 465], 3272493/10^8, 227354875/10^8⟩
theorem cell3082_ok : cell3082.linearCheck = true ∨ cell3082.check = true :=
  Or.inl (by decide +kernel)

def cell3083 : QuadraticCell :=
  ⟨96, ![2, 42, 64, 66, 78], ![15, 255, 387, 399, 471], 3272493/10^8, 230415379/10^8⟩
theorem cell3083_ok : cell3083.linearCheck = true ∨ cell3083.check = true :=
  Or.inr (by decide +kernel)

def cell3084 : QuadraticCell :=
  ⟨96, ![2, 42, 64, 66, 79], ![15, 255, 387, 399, 477], 3272493/10^8, 229355065/10^8⟩
theorem cell3084_ok : cell3084.linearCheck = true ∨ cell3084.check = true :=
  Or.inr (by decide +kernel)

def cell3085 : QuadraticCell :=
  ⟨96, ![2, 42, 64, 67, 79], ![15, 255, 387, 405, 477], 3272493/10^8, 233305046/10^8⟩
theorem cell3085_ok : cell3085.linearCheck = true ∨ cell3085.check = true :=
  Or.inr (by decide +kernel)

def cell3086 : QuadraticCell :=
  ⟨96, ![2, 42, 65, 65, 76], ![15, 255, 393, 393, 459], 3272493/10^8, 232150502/10^8⟩
theorem cell3086_ok : cell3086.linearCheck = true ∨ cell3086.check = true :=
  Or.inr (by decide +kernel)

def cell3087 : QuadraticCell :=
  ⟨96, ![2, 42, 65, 65, 77], ![15, 255, 393, 393, 465], 3272493/10^8, 231567349/10^8⟩
theorem cell3087_ok : cell3087.linearCheck = true ∨ cell3087.check = true :=
  Or.inr (by decide +kernel)

def cell3088 : QuadraticCell :=
  ⟨96, ![2, 43, 64, 64, 76], ![15, 261, 387, 387, 459], 3272493/10^8, 229876000/10^8⟩
theorem cell3088_ok : cell3088.linearCheck = true ∨ cell3088.check = true :=
  Or.inr (by decide +kernel)

def cell3089 : QuadraticCell :=
  ⟨96, ![2, 43, 64, 64, 77], ![15, 261, 387, 387, 465], 3272493/10^8, 228908940/10^8⟩
theorem cell3089_ok : cell3089.linearCheck = true ∨ cell3089.check = true :=
  Or.inr (by decide +kernel)

def cell3090 : QuadraticCell :=
  ⟨96, ![2, 43, 64, 65, 76], ![15, 261, 387, 393, 459], 3272493/10^8, 233754465/10^8⟩
theorem cell3090_ok : cell3090.linearCheck = true ∨ cell3090.check = true :=
  Or.inr (by decide +kernel)

def cell3091 : QuadraticCell :=
  ⟨96, ![2, 43, 64, 65, 77], ![15, 261, 387, 393, 465], 3272493/10^8, 232933544/10^8⟩
theorem cell3091_ok : cell3091.linearCheck = true ∨ cell3091.check = true :=
  Or.inr (by decide +kernel)

def cell3092 : QuadraticCell :=
  ⟨96, ![2, 44, 62, 64, 74], ![15, 267, 375, 387, 447], 3272493/10^8, 229467369/10^8⟩
theorem cell3092_ok : cell3092.linearCheck = true ∨ cell3092.check = true :=
  Or.inr (by decide +kernel)

def cell3093 : QuadraticCell :=
  ⟨96, ![2, 44, 62, 64, 75], ![15, 267, 375, 387, 453], 3272493/10^8, 228624926/10^8⟩
theorem cell3093_ok : cell3093.linearCheck = true ∨ cell3093.check = true :=
  Or.inr (by decide +kernel)

def cell3094 : QuadraticCell :=
  ⟨96, ![2, 44, 62, 65, 74], ![15, 267, 375, 393, 447], 3272493/10^8, 232739019/10^8⟩
theorem cell3094_ok : cell3094.linearCheck = true ∨ cell3094.check = true :=
  Or.inr (by decide +kernel)

def cell3095 : QuadraticCell :=
  ⟨96, ![2, 44, 62, 65, 75], ![15, 267, 375, 393, 453], 3272493/10^8, 232054906/10^8⟩
theorem cell3095_ok : cell3095.linearCheck = true ∨ cell3095.check = true :=
  Or.inr (by decide +kernel)

def cell3096 : QuadraticCell :=
  ⟨96, ![2, 44, 63, 64, 74], ![15, 267, 381, 387, 447], 3272493/10^8, 233445395/10^8⟩
theorem cell3096_ok : cell3096.linearCheck = true ∨ cell3096.check = true :=
  Or.inr (by decide +kernel)

def cell3097 : QuadraticCell :=
  ⟨96, ![2, 44, 63, 64, 75], ![15, 267, 381, 387, 453], 3272493/10^8, 232747491/10^8⟩
theorem cell3097_ok : cell3097.linearCheck = true ∨ cell3097.check = true :=
  Or.inr (by decide +kernel)

def cell3098 : QuadraticCell :=
  ⟨96, ![2, 44, 67, 67, 76], ![15, 267, 405, 405, 459], 3272493/10^8, 258391041/10^8⟩
theorem cell3098_ok : cell3098.linearCheck = true ∨ cell3098.check = true :=
  Or.inr (by decide +kernel)

def cell3099 : QuadraticCell :=
  ⟨96, ![2, 44, 67, 67, 77], ![15, 267, 405, 405, 465], 3272493/10^8, 258186879/10^8⟩
theorem cell3099_ok : cell3099.linearCheck = true ∨ cell3099.check = true :=
  Or.inr (by decide +kernel)

def cell3100 : QuadraticCell :=
  ⟨96, ![2, 44, 67, 67, 78], ![15, 267, 405, 405, 471], 3272493/10^8, 257720416/10^8⟩
theorem cell3100_ok : cell3100.linearCheck = true ∨ cell3100.check = true :=
  Or.inr (by decide +kernel)

def cell3101 : QuadraticCell :=
  ⟨96, ![2, 44, 67, 67, 79], ![15, 267, 405, 405, 477], 3272493/10^8, 256992231/10^8⟩
theorem cell3101_ok : cell3101.linearCheck = true ∨ cell3101.check = true :=
  Or.inr (by decide +kernel)

def cell3102 : QuadraticCell :=
  ⟨96, ![2, 45, 65, 67, 76], ![15, 273, 393, 405, 459], 3272493/10^8, 256703758/10^8⟩
theorem cell3102_ok : cell3102.linearCheck = true ∨ cell3102.check = true :=
  Or.inr (by decide +kernel)

def cell3103 : QuadraticCell :=
  ⟨96, ![2, 45, 66, 66, 76], ![15, 273, 399, 399, 459], 3272493/10^8, 257059500/10^8⟩
theorem cell3103_ok : cell3103.linearCheck = true ∨ cell3103.check = true :=
  Or.inr (by decide +kernel)

def cell3104 : QuadraticCell :=
  ⟨96, ![2, 45, 66, 66, 77], ![15, 273, 399, 399, 465], 3272493/10^8, 256506158/10^8⟩
theorem cell3104_ok : cell3104.linearCheck = true ∨ cell3104.check = true :=
  Or.inr (by decide +kernel)

def cell3105 : QuadraticCell :=
  ⟨96, ![2, 45, 66, 67, 76], ![15, 273, 399, 405, 459], 3272493/10^8, 260578859/10^8⟩
theorem cell3105_ok : cell3105.linearCheck = true ∨ cell3105.check = true :=
  Or.inr (by decide +kernel)

def cell3106 : QuadraticCell :=
  ⟨96, ![2, 45, 66, 67, 77], ![15, 273, 399, 405, 465], 3272493/10^8, 260163620/10^8⟩
theorem cell3106_ok : cell3106.linearCheck = true ∨ cell3106.check = true :=
  Or.inr (by decide +kernel)

def cell3107 : QuadraticCell :=
  ⟨96, ![2, 45, 66, 67, 78], ![15, 273, 399, 405, 471], 3272493/10^8, 259485042/10^8⟩
theorem cell3107_ok : cell3107.linearCheck = true ∨ cell3107.check = true :=
  Or.inr (by decide +kernel)

def cell3108 : QuadraticCell :=
  ⟨96, ![2, 45, 66, 67, 79], ![15, 273, 399, 405, 477], 3272493/10^8, 258543973/10^8⟩
theorem cell3108_ok : cell3108.linearCheck = true ∨ cell3108.check = true :=
  Or.inr (by decide +kernel)

def cell3109 : QuadraticCell :=
  ⟨96, ![2, 45, 67, 67, 76], ![15, 273, 405, 405, 459], 3272493/10^8, 264213436/10^8⟩
theorem cell3109_ok : cell3109.linearCheck = true ∨ cell3109.check = true :=
  Or.inl (by decide +kernel)

def cell3110 : QuadraticCell :=
  ⟨96, ![2, 45, 67, 67, 77], ![15, 273, 405, 405, 465], 3272493/10^8, 263932667/10^8⟩
theorem cell3110_ok : cell3110.linearCheck = true ∨ cell3110.check = true :=
  Or.inl (by decide +kernel)

def cell3111 : QuadraticCell :=
  ⟨96, ![2, 45, 67, 67, 78], ![15, 273, 405, 405, 471], 3272493/10^8, 263386067/10^8⟩
theorem cell3111_ok : cell3111.linearCheck = true ∨ cell3111.check = true :=
  Or.inl (by decide +kernel)

def cell3112 : QuadraticCell :=
  ⟨96, ![2, 45, 67, 67, 79], ![15, 273, 405, 405, 477], 3272493/10^8, 262574328/10^8⟩
theorem cell3112_ok : cell3112.linearCheck = true ∨ cell3112.check = true :=
  Or.inl (by decide +kernel)

def cell3113 : QuadraticCell :=
  ⟨96, ![2, 46, 64, 66, 74], ![15, 279, 387, 399, 447], 3272493/10^8, 256496670/10^8⟩
theorem cell3113_ok : cell3113.linearCheck = true ∨ cell3113.check = true :=
  Or.inr (by decide +kernel)

def cell3114 : QuadraticCell :=
  ⟨96, ![2, 46, 64, 67, 74], ![15, 279, 387, 405, 447], 3272493/10^8, 259447983/10^8⟩
theorem cell3114_ok : cell3114.linearCheck = true ∨ cell3114.check = true :=
  Or.inr (by decide +kernel)

def cell3115 : QuadraticCell :=
  ⟨96, ![2, 46, 64, 67, 75], ![15, 279, 387, 405, 453], 3272493/10^8, 259239867/10^8⟩
theorem cell3115_ok : cell3115.linearCheck = true ∨ cell3115.check = true :=
  Or.inr (by decide +kernel)

def cell3116 : QuadraticCell :=
  ⟨96, ![2, 46, 65, 66, 74], ![15, 279, 393, 399, 447], 3272493/10^8, 260180489/10^8⟩
theorem cell3116_ok : cell3116.linearCheck = true ∨ cell3116.check = true :=
  Or.inr (by decide +kernel)

def cell3117 : QuadraticCell :=
  ⟨96, ![2, 46, 65, 66, 75], ![15, 279, 393, 399, 453], 3272493/10^8, 259960989/10^8⟩
theorem cell3117_ok : cell3117.linearCheck = true ∨ cell3117.check = true :=
  Or.inr (by decide +kernel)

def cell3118 : QuadraticCell :=
  ⟨96, ![2, 46, 65, 67, 74], ![15, 279, 393, 405, 447], 3272493/10^8, 263251803/10^8⟩
theorem cell3118_ok : cell3118.linearCheck = true ∨ cell3118.check = true :=
  Or.inl (by decide +kernel)

def cell3119 : QuadraticCell :=
  ⟨96, ![2, 46, 65, 67, 75], ![15, 279, 393, 405, 453], 3272493/10^8, 263175815/10^8⟩
theorem cell3119_ok : cell3119.linearCheck = true ∨ cell3119.check = true :=
  Or.inl (by decide +kernel)

def cell3120 : QuadraticCell :=
  ⟨96, ![2, 46, 66, 66, 76], ![15, 279, 399, 399, 459], 3272493/10^8, 263192133/10^8⟩
theorem cell3120_ok : cell3120.linearCheck = true ∨ cell3120.check = true :=
  Or.inl (by decide +kernel)

def cell3121 : QuadraticCell :=
  ⟨96, ![2, 46, 66, 66, 77], ![15, 279, 399, 399, 465], 3272493/10^8, 262579592/10^8⟩
theorem cell3121_ok : cell3121.linearCheck = true ∨ cell3121.check = true :=
  Or.inl (by decide +kernel)

def cell3122 : QuadraticCell :=
  ⟨96, ![2, 46, 66, 66, 78], ![15, 279, 399, 399, 471], 3272493/10^8, 261702519/10^8⟩
theorem cell3122_ok : cell3122.linearCheck = true ∨ cell3122.check = true :=
  Or.inl (by decide +kernel)

def cell3123 : QuadraticCell :=
  ⟨96, ![2, 46, 66, 66, 79], ![15, 279, 399, 399, 477], 3272493/10^8, 260562023/10^8⟩
theorem cell3123_ok : cell3123.linearCheck = true ∨ cell3123.check = true :=
  Or.inr (by decide +kernel)

def cell3124 : QuadraticCell :=
  ⟨96, ![2, 46, 66, 67, 76], ![15, 279, 399, 405, 459], 3272493/10^8, 266661887/10^8⟩
theorem cell3124_ok : cell3124.linearCheck = true ∨ cell3124.check = true :=
  Or.inl (by decide +kernel)

def cell3125 : QuadraticCell :=
  ⟨96, ![2, 46, 66, 67, 77], ![15, 279, 399, 405, 465], 3272493/10^8, 266184993/10^8⟩
theorem cell3125_ok : cell3125.linearCheck = true ∨ cell3125.check = true :=
  Or.inl (by decide +kernel)

def cell3126 : QuadraticCell :=
  ⟨96, ![2, 46, 66, 67, 78], ![15, 279, 399, 405, 471], 3272493/10^8, 265441155/10^8⟩
theorem cell3126_ok : cell3126.linearCheck = true ∨ cell3126.check = true :=
  Or.inl (by decide +kernel)

def cell3127 : QuadraticCell :=
  ⟨96, ![2, 46, 66, 67, 79], ![15, 279, 399, 405, 477], 3272493/10^8, 264431324/10^8⟩
theorem cell3127_ok : cell3127.linearCheck = true ∨ cell3127.check = true :=
  Or.inl (by decide +kernel)

def cell3128 : QuadraticCell :=
  ⟨96, ![2, 46, 67, 67, 76], ![15, 279, 405, 405, 459], 3272493/10^8, 270245570/10^8⟩
theorem cell3128_ok : cell3128.linearCheck = true ∨ cell3128.check = true :=
  Or.inl (by decide +kernel)

def cell3129 : QuadraticCell :=
  ⟨96, ![2, 46, 67, 67, 77], ![15, 279, 405, 405, 465], 3272493/10^8, 269900911/10^8⟩
theorem cell3129_ok : cell3129.linearCheck = true ∨ cell3129.check = true :=
  Or.inl (by decide +kernel)

def cell3130 : QuadraticCell :=
  ⟨96, ![2, 46, 67, 67, 78], ![15, 279, 405, 405, 471], 3272493/10^8, 269286925/10^8⟩
theorem cell3130_ok : cell3130.linearCheck = true ∨ cell3130.check = true :=
  Or.inl (by decide +kernel)

def cell3131 : QuadraticCell :=
  ⟨96, ![2, 46, 67, 67, 79], ![15, 279, 405, 405, 477], 3272493/10^8, 268404406/10^8⟩
theorem cell3131_ok : cell3131.linearCheck = true ∨ cell3131.check = true :=
  Or.inl (by decide +kernel)

def cell3132 : QuadraticCell :=
  ⟨96, ![2, 47, 64, 66, 74], ![15, 285, 387, 399, 447], 3272493/10^8, 262919843/10^8⟩
theorem cell3132_ok : cell3132.linearCheck = true ∨ cell3132.check = true :=
  Or.inl (by decide +kernel)

def cell3133 : QuadraticCell :=
  ⟨96, ![2, 47, 64, 66, 75], ![15, 285, 387, 399, 453], 3272493/10^8, 262531067/10^8⟩
theorem cell3133_ok : cell3133.linearCheck = true ∨ cell3133.check = true :=
  Or.inl (by decide +kernel)

def cell3134 : QuadraticCell :=
  ⟨96, ![2, 47, 64, 67, 74], ![15, 285, 387, 405, 447], 3272493/10^8, 265841539/10^8⟩
theorem cell3134_ok : cell3134.linearCheck = true ∨ cell3134.check = true :=
  Or.inl (by decide +kernel)

def cell3135 : QuadraticCell :=
  ⟨96, ![2, 47, 64, 67, 75], ![15, 285, 387, 405, 453], 3272493/10^8, 265596707/10^8⟩
theorem cell3135_ok : cell3135.linearCheck = true ∨ cell3135.check = true :=
  Or.inl (by decide +kernel)

def cell3136 : QuadraticCell :=
  ⟨96, ![2, 47, 65, 66, 74], ![15, 285, 393, 399, 447], 3272493/10^8, 266576374/10^8⟩
theorem cell3136_ok : cell3136.linearCheck = true ∨ cell3136.check = true :=
  Or.inl (by decide +kernel)

def cell3137 : QuadraticCell :=
  ⟨96, ![2, 47, 65, 66, 75], ![15, 285, 393, 399, 453], 3272493/10^8, 266320532/10^8⟩
theorem cell3137_ok : cell3137.linearCheck = true ∨ cell3137.check = true :=
  Or.inl (by decide +kernel)

def cell3138 : QuadraticCell :=
  ⟨96, ![2, 47, 65, 67, 74], ![15, 285, 393, 405, 447], 3272493/10^8, 269615938/10^8⟩
theorem cell3138_ok : cell3138.linearCheck = true ∨ cell3138.check = true :=
  Or.inl (by decide +kernel)

def cell3139 : QuadraticCell :=
  ⟨96, ![2, 47, 65, 67, 75], ![15, 285, 393, 405, 453], 3272493/10^8, 269500623/10^8⟩
theorem cell3139_ok : cell3139.linearCheck = true ∨ cell3139.check = true :=
  Or.inl (by decide +kernel)

def cell3140 : QuadraticCell :=
  ⟨96, ![2, 47, 66, 66, 76], ![15, 285, 399, 399, 459], 3272493/10^8, 269475433/10^8⟩
theorem cell3140_ok : cell3140.linearCheck = true ∨ cell3140.check = true :=
  Or.inl (by decide +kernel)

def cell3141 : QuadraticCell :=
  ⟨96, ![2, 47, 66, 66, 77], ![15, 285, 399, 399, 465], 3272493/10^8, 268816253/10^8⟩
theorem cell3141_ok : cell3141.linearCheck = true ∨ cell3141.check = true :=
  Or.inl (by decide +kernel)

def cell3142 : QuadraticCell :=
  ⟨96, ![2, 47, 66, 66, 78], ![15, 285, 399, 399, 471], 3272493/10^8, 267888905/10^8⟩
theorem cell3142_ok : cell3142.linearCheck = true ∨ cell3142.check = true :=
  Or.inl (by decide +kernel)

def cell3143 : QuadraticCell :=
  ⟨96, ![2, 47, 66, 66, 79], ![15, 285, 399, 399, 477], 3272493/10^8, 266694588/10^8⟩
theorem cell3143_ok : cell3143.linearCheck = true ∨ cell3143.check = true :=
  Or.inl (by decide +kernel)

def cell3144 : QuadraticCell :=
  ⟨96, ![2, 47, 66, 67, 76], ![15, 285, 399, 405, 459], 3272493/10^8, 272905914/10^8⟩
theorem cell3144_ok : cell3144.linearCheck = true ∨ cell3144.check = true :=
  Or.inl (by decide +kernel)

def cell3145 : QuadraticCell :=
  ⟨96, ![2, 47, 66, 67, 77], ![15, 285, 399, 405, 465], 3272493/10^8, 272379794/10^8⟩
theorem cell3145_ok : cell3145.linearCheck = true ∨ cell3145.check = true :=
  Or.inl (by decide +kernel)

def cell3146 : QuadraticCell :=
  ⟨96, ![2, 47, 66, 67, 78], ![15, 285, 399, 405, 471], 3272493/10^8, 271583191/10^8⟩
theorem cell3146_ok : cell3146.linearCheck = true ∨ cell3146.check = true :=
  Or.inl (by decide +kernel)

def cell3147 : QuadraticCell :=
  ⟨96, ![2, 47, 66, 67, 79], ![15, 285, 399, 405, 477], 3272493/10^8, 270517146/10^8⟩
theorem cell3147_ok : cell3147.linearCheck = true ∨ cell3147.check = true :=
  Or.inl (by decide +kernel)

def cell3148 : QuadraticCell :=
  ⟨96, ![2, 47, 67, 67, 76], ![15, 285, 405, 405, 459], 3272493/10^8, 276448748/10^8⟩
theorem cell3148_ok : cell3148.linearCheck = true ∨ cell3148.check = true :=
  Or.inl (by decide +kernel)

def cell3149 : QuadraticCell :=
  ⟨96, ![2, 47, 67, 67, 77], ![15, 285, 405, 405, 465], 3272493/10^8, 276052477/10^8⟩
theorem cell3149_ok : cell3149.linearCheck = true ∨ cell3149.check = true :=
  Or.inl (by decide +kernel)

def cell3150 : QuadraticCell :=
  ⟨96, ![2, 47, 67, 67, 78], ![15, 285, 405, 405, 471], 3272493/10^8, 275383436/10^8⟩
theorem cell3150_ok : cell3150.linearCheck = true ∨ cell3150.check = true :=
  Or.inl (by decide +kernel)

def cell3151 : QuadraticCell :=
  ⟨96, ![2, 47, 67, 67, 79], ![15, 285, 405, 405, 477], 3272493/10^8, 274442512/10^8⟩
theorem cell3151_ok : cell3151.linearCheck = true ∨ cell3151.check = true :=
  Or.inl (by decide +kernel)

def cell3152 : QuadraticCell :=
  ⟨96, ![2, 50, 52, 64, 66], ![15, 303, 315, 387, 399], 3272493/10^8, 224798842/10^8⟩
theorem cell3152_ok : cell3152.linearCheck = true ∨ cell3152.check = true :=
  Or.inl (by decide +kernel)

def cell3153 : QuadraticCell :=
  ⟨96, ![2, 50, 52, 64, 67], ![15, 303, 315, 387, 405], 3272493/10^8, 224714956/10^8⟩
theorem cell3153_ok : cell3153.linearCheck = true ∨ cell3153.check = true :=
  Or.inl (by decide +kernel)

def cell3154 : QuadraticCell :=
  ⟨96, ![2, 50, 52, 65, 66], ![15, 303, 315, 393, 399], 3272493/10^8, 225569004/10^8⟩
theorem cell3154_ok : cell3154.linearCheck = true ∨ cell3154.check = true :=
  Or.inl (by decide +kernel)

def cell3155 : QuadraticCell :=
  ⟨96, ![2, 50, 52, 65, 67], ![15, 303, 315, 393, 405], 3272493/10^8, 225673609/10^8⟩
theorem cell3155_ok : cell3155.linearCheck = true ∨ cell3155.check = true :=
  Or.inl (by decide +kernel)

def cell3156 : QuadraticCell :=
  ⟨96, ![2, 50, 52, 82, 84], ![15, 303, 315, 495, 507], 3272493/10^8, 224324695/10^8⟩
theorem cell3156_ok : cell3156.linearCheck = true ∨ cell3156.check = true :=
  Or.inl (by decide +kernel)

def cell3157 : QuadraticCell :=
  ⟨96, ![2, 50, 52, 82, 85], ![15, 303, 315, 495, 513], 3272493/10^8, 223293305/10^8⟩
theorem cell3157_ok : cell3157.linearCheck = true ∨ cell3157.check = true :=
  Or.inl (by decide +kernel)

def cell3158 : QuadraticCell :=
  ⟨96, ![2, 50, 52, 83, 84], ![15, 303, 315, 501, 507], 3272493/10^8, 224146660/10^8⟩
theorem cell3158_ok : cell3158.linearCheck = true ∨ cell3158.check = true :=
  Or.inl (by decide +kernel)

def cell3159 : QuadraticCell :=
  ⟨96, ![2, 50, 52, 83, 85], ![15, 303, 315, 501, 513], 3272493/10^8, 223304651/10^8⟩
theorem cell3159_ok : cell3159.linearCheck = true ∨ cell3159.check = true :=
  Or.inl (by decide +kernel)

def cell3160 : QuadraticCell :=
  ⟨96, ![2, 50, 52, 84, 84], ![15, 303, 315, 507, 507], 3272493/10^8, 223731437/10^8⟩
theorem cell3160_ok : cell3160.linearCheck = true ∨ cell3160.check = true :=
  Or.inl (by decide +kernel)

def cell3161 : QuadraticCell :=
  ⟨96, ![2, 50, 52, 84, 85], ![15, 303, 315, 507, 513], 3272493/10^8, 223079487/10^8⟩
theorem cell3161_ok : cell3161.linearCheck = true ∨ cell3161.check = true :=
  Or.inl (by decide +kernel)

def cell3162 : QuadraticCell :=
  ⟨96, ![2, 50, 52, 85, 85], ![15, 303, 315, 513, 513], 3272493/10^8, 222618063/10^8⟩
theorem cell3162_ok : cell3162.linearCheck = true ∨ cell3162.check = true :=
  Or.inl (by decide +kernel)

def cell3163 : QuadraticCell :=
  ⟨96, ![2, 50, 53, 64, 66], ![15, 303, 321, 387, 399], 3272493/10^8, 229916411/10^8⟩
theorem cell3163_ok : cell3163.linearCheck = true ∨ cell3163.check = true :=
  Or.inr (by decide +kernel)

def cell3164 : QuadraticCell :=
  ⟨96, ![2, 50, 53, 64, 67], ![15, 303, 321, 387, 405], 3272493/10^8, 229947785/10^8⟩
theorem cell3164_ok : cell3164.linearCheck = true ∨ cell3164.check = true :=
  Or.inr (by decide +kernel)

def cell3165 : QuadraticCell :=
  ⟨96, ![2, 50, 53, 65, 66], ![15, 303, 321, 393, 399], 3272493/10^8, 230800716/10^8⟩
theorem cell3165_ok : cell3165.linearCheck = true ∨ cell3165.check = true :=
  Or.inr (by decide +kernel)

def cell3166 : QuadraticCell :=
  ⟨96, ![2, 50, 53, 65, 67], ![15, 303, 321, 393, 405], 3272493/10^8, 231015820/10^8⟩
theorem cell3166_ok : cell3166.linearCheck = true ∨ cell3166.check = true :=
  Or.inr (by decide +kernel)

def cell3167 : QuadraticCell :=
  ⟨96, ![2, 50, 53, 82, 84], ![15, 303, 321, 495, 507], 3272493/10^8, 230480721/10^8⟩
theorem cell3167_ok : cell3167.linearCheck = true ∨ cell3167.check = true :=
  Or.inr (by decide +kernel)

def cell3168 : QuadraticCell :=
  ⟨96, ![2, 50, 53, 82, 85], ![15, 303, 321, 495, 513], 3272493/10^8, 229383679/10^8⟩
theorem cell3168_ok : cell3168.linearCheck = true ∨ cell3168.check = true :=
  Or.inr (by decide +kernel)

def cell3169 : QuadraticCell :=
  ⟨96, ![2, 50, 53, 83, 84], ![15, 303, 321, 501, 507], 3272493/10^8, 230236281/10^8⟩
theorem cell3169_ok : cell3169.linearCheck = true ∨ cell3169.check = true :=
  Or.inr (by decide +kernel)

def cell3170 : QuadraticCell :=
  ⟨96, ![2, 50, 53, 83, 85], ![15, 303, 321, 501, 513], 3272493/10^8, 229323276/10^8⟩
theorem cell3170_ok : cell3170.linearCheck = true ∨ cell3170.check = true :=
  Or.inr (by decide +kernel)

def cell3171 : QuadraticCell :=
  ⟨96, ![2, 50, 53, 84, 84], ![15, 303, 321, 507, 507], 3272493/10^8, 229749639/10^8⟩
theorem cell3171_ok : cell3171.linearCheck = true ∨ cell3171.check = true :=
  Or.inr (by decide +kernel)

def cell3172 : QuadraticCell :=
  ⟨96, ![2, 50, 53, 84, 85], ![15, 303, 321, 507, 513], 3272493/10^8, 229021345/10^8⟩
theorem cell3172_ok : cell3172.linearCheck = true ∨ cell3172.check = true :=
  Or.inr (by decide +kernel)

def cell3173 : QuadraticCell :=
  ⟨96, ![2, 50, 53, 85, 85], ![15, 303, 321, 513, 513], 3272493/10^8, 228478225/10^8⟩
theorem cell3173_ok : cell3173.linearCheck = true ∨ cell3173.check = true :=
  Or.inl (by decide +kernel)

def cell3174 : QuadraticCell :=
  ⟨96, ![2, 51, 52, 64, 66], ![15, 309, 315, 387, 399], 3272493/10^8, 230399743/10^8⟩
theorem cell3174_ok : cell3174.linearCheck = true ∨ cell3174.check = true :=
  Or.inr (by decide +kernel)

def cell3175 : QuadraticCell :=
  ⟨96, ![2, 51, 52, 64, 67], ![15, 309, 315, 387, 405], 3272493/10^8, 230410840/10^8⟩
theorem cell3175_ok : cell3175.linearCheck = true ∨ cell3175.check = true :=
  Or.inr (by decide +kernel)

def cell3176 : QuadraticCell :=
  ⟨96, ![2, 51, 52, 65, 66], ![15, 309, 315, 393, 399], 3272493/10^8, 231263992/10^8⟩
theorem cell3176_ok : cell3176.linearCheck = true ∨ cell3176.check = true :=
  Or.inr (by decide +kernel)

def cell3177 : QuadraticCell :=
  ⟨96, ![2, 51, 52, 65, 67], ![15, 309, 315, 393, 405], 3272493/10^8, 231458544/10^8⟩
theorem cell3177_ok : cell3177.linearCheck = true ∨ cell3177.check = true :=
  Or.inr (by decide +kernel)

def cell3178 : QuadraticCell :=
  ⟨96, ![2, 51, 52, 82, 84], ![15, 309, 315, 495, 507], 3272493/10^8, 230143539/10^8⟩
theorem cell3178_ok : cell3178.linearCheck = true ∨ cell3178.check = true :=
  Or.inr (by decide +kernel)

def cell3179 : QuadraticCell :=
  ⟨96, ![2, 51, 52, 82, 85], ![15, 309, 315, 495, 513], 3272493/10^8, 229024548/10^8⟩
theorem cell3179_ok : cell3179.linearCheck = true ∨ cell3179.check = true :=
  Or.inr (by decide +kernel)

def cell3180 : QuadraticCell :=
  ⟨96, ![2, 51, 52, 83, 84], ![15, 309, 315, 501, 507], 3272493/10^8, 229876888/10^8⟩
theorem cell3180_ok : cell3180.linearCheck = true ∨ cell3180.check = true :=
  Or.inr (by decide +kernel)

def cell3181 : QuadraticCell :=
  ⟨96, ![2, 51, 52, 83, 85], ![15, 309, 315, 501, 513], 3272493/10^8, 228942109/10^8⟩
theorem cell3181_ok : cell3181.linearCheck = true ∨ cell3181.check = true :=
  Or.inr (by decide +kernel)

def cell3182 : QuadraticCell :=
  ⟨96, ![2, 51, 52, 84, 84], ![15, 309, 315, 507, 507], 3272493/10^8, 229368336/10^8⟩
theorem cell3182_ok : cell3182.linearCheck = true ∨ cell3182.check = true :=
  Or.inr (by decide +kernel)

def cell3183 : QuadraticCell :=
  ⟨96, ![2, 51, 52, 84, 85], ![15, 309, 315, 507, 513], 3272493/10^8, 228618457/10^8⟩
theorem cell3183_ok : cell3183.linearCheck = true ∨ cell3183.check = true :=
  Or.inr (by decide +kernel)

def cell3184 : QuadraticCell :=
  ⟨96, ![2, 51, 52, 85, 85], ![15, 309, 315, 513, 513], 3272493/10^8, 228053956/10^8⟩
theorem cell3184_ok : cell3184.linearCheck = true ∨ cell3184.check = true :=
  Or.inl (by decide +kernel)

def cell3185 : QuadraticCell :=
  ⟨96, ![2, 51, 53, 84, 85], ![15, 309, 321, 507, 513], 3272493/10^8, 234600998/10^8⟩
theorem cell3185_ok : cell3185.linearCheck = true ∨ cell3185.check = true :=
  Or.inr (by decide +kernel)

def cell3186 : QuadraticCell :=
  ⟨96, ![2, 51, 53, 85, 85], ![15, 309, 321, 513, 513], 3272493/10^8, 233959430/10^8⟩
theorem cell3186_ok : cell3186.linearCheck = true ∨ cell3186.check = true :=
  Or.inr (by decide +kernel)

def cell3187 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 62, 62], ![15, 315, 315, 375, 375], 3272493/10^8, 231694513/10^8⟩
theorem cell3187_ok : cell3187.linearCheck = true ∨ cell3187.check = true :=
  Or.inr (by decide +kernel)

def cell3188 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 62, 63], ![15, 315, 315, 375, 381], 3272493/10^8, 232427195/10^8⟩
theorem cell3188_ok : cell3188.linearCheck = true ∨ cell3188.check = true :=
  Or.inr (by decide +kernel)

def cell3189 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 63, 63], ![15, 315, 315, 381, 381], 3272493/10^8, 233341161/10^8⟩
theorem cell3189_ok : cell3189.linearCheck = true ∨ cell3189.check = true :=
  Or.inr (by decide +kernel)

def cell3190 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 64, 64], ![15, 315, 315, 387, 387], 3272493/10^8, 234860970/10^8⟩
theorem cell3190_ok : cell3190.linearCheck = true ∨ cell3190.check = true :=
  Or.inr (by decide +kernel)

def cell3191 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 64, 65], ![15, 315, 315, 387, 393], 3272493/10^8, 235465566/10^8⟩
theorem cell3191_ok : cell3191.linearCheck = true ∨ cell3191.check = true :=
  Or.inr (by decide +kernel)

def cell3192 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 83, 85], ![15, 315, 315, 501, 513], 3272493/10^8, 234824136/10^8⟩
theorem cell3192_ok : cell3192.linearCheck = true ∨ cell3192.check = true :=
  Or.inr (by decide +kernel)

def cell3193 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 84, 85], ![15, 315, 315, 507, 513], 3272493/10^8, 234417284/10^8⟩
theorem cell3193_ok : cell3193.linearCheck = true ∨ cell3193.check = true :=
  Or.inr (by decide +kernel)

def cell3194 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 84, 86], ![15, 315, 315, 507, 519], 3272493/10^8, 233339834/10^8⟩
theorem cell3194_ok : cell3194.linearCheck = true ∨ cell3194.check = true :=
  Or.inr (by decide +kernel)

def cell3195 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 84, 87], ![15, 315, 315, 507, 525], 3272493/10^8, 232018709/10^8⟩
theorem cell3195_ok : cell3195.linearCheck = true ∨ cell3195.check = true :=
  Or.inr (by decide +kernel)

def cell3196 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 85, 85], ![15, 315, 315, 513, 513], 3272493/10^8, 233765033/10^8⟩
theorem cell3196_ok : cell3196.linearCheck = true ∨ cell3196.check = true :=
  Or.inr (by decide +kernel)

def cell3197 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 85, 86], ![15, 315, 315, 513, 519], 3272493/10^8, 232868129/10^8⟩
theorem cell3197_ok : cell3197.linearCheck = true ∨ cell3197.check = true :=
  Or.inr (by decide +kernel)

def cell3198 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 85, 87], ![15, 315, 315, 513, 525], 3272493/10^8, 231727597/10^8⟩
theorem cell3198_ok : cell3198.linearCheck = true ∨ cell3198.check = true :=
  Or.inr (by decide +kernel)

def cell3199 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 86, 86], ![15, 315, 315, 519, 519], 3272493/10^8, 232152284/10^8⟩
theorem cell3199_ok : cell3199.linearCheck = true ∨ cell3199.check = true :=
  Or.inr (by decide +kernel)

def cell3200 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 86, 87], ![15, 315, 315, 519, 525], 3272493/10^8, 231193115/10^8⟩
theorem cell3200_ok : cell3200.linearCheck = true ∨ cell3200.check = true :=
  Or.inr (by decide +kernel)

def cell3201 : QuadraticCell :=
  ⟨96, ![2, 52, 52, 87, 87], ![15, 315, 315, 525, 525], 3272493/10^8, 230415870/10^8⟩
theorem cell3201_ok : cell3201.linearCheck = true ∨ cell3201.check = true :=
  Or.inr (by decide +kernel)

def cell3202 : QuadraticCell :=
  ⟨96, ![2, 53, 54, 67, 67], ![15, 321, 327, 405, 405], 3272493/10^8, 255424713/10^8⟩
theorem cell3202_ok : cell3202.linearCheck = true ∨ cell3202.check = true :=
  Or.inr (by decide +kernel)

def cell3203 : QuadraticCell :=
  ⟨96, ![2, 53, 55, 66, 66], ![15, 321, 333, 399, 399], 3272493/10^8, 258859684/10^8⟩
theorem cell3203_ok : cell3203.linearCheck = true ∨ cell3203.check = true :=
  Or.inr (by decide +kernel)

def cell3204 : QuadraticCell :=
  ⟨96, ![2, 53, 55, 66, 67], ![15, 321, 333, 399, 405], 3272493/10^8, 259716576/10^8⟩
theorem cell3204_ok : cell3204.linearCheck = true ∨ cell3204.check = true :=
  Or.inr (by decide +kernel)

def cell3205 : QuadraticCell :=
  ⟨96, ![2, 53, 55, 67, 67], ![15, 321, 333, 405, 405], 3272493/10^8, 260734936/10^8⟩
theorem cell3205_ok : cell3205.linearCheck = true ∨ cell3205.check = true :=
  Or.inr (by decide +kernel)

def cell3206 : QuadraticCell :=
  ⟨96, ![2, 53, 55, 84, 84], ![15, 321, 333, 507, 507], 3272493/10^8, 260089996/10^8⟩
theorem cell3206_ok : cell3206.linearCheck = true ∨ cell3206.check = true :=
  Or.inr (by decide +kernel)

def cell3207 : QuadraticCell :=
  ⟨96, ![2, 53, 55, 84, 85], ![15, 321, 333, 507, 513], 3272493/10^8, 259035700/10^8⟩
theorem cell3207_ok : cell3207.linearCheck = true ∨ cell3207.check = true :=
  Or.inr (by decide +kernel)

def cell3208 : QuadraticCell :=
  ⟨96, ![2, 53, 55, 84, 86], ![15, 321, 333, 507, 519], 3272493/10^8, 257720095/10^8⟩
theorem cell3208_ok : cell3208.linearCheck = true ∨ cell3208.check = true :=
  Or.inr (by decide +kernel)

def cell3209 : QuadraticCell :=
  ⟨96, ![2, 53, 55, 84, 87], ![15, 321, 333, 507, 525], 3272493/10^8, 256144834/10^8⟩
theorem cell3209_ok : cell3209.linearCheck = true ∨ cell3209.check = true :=
  Or.inr (by decide +kernel)

def cell3210 : QuadraticCell :=
  ⟨96, ![2, 53, 55, 85, 85], ![15, 321, 333, 513, 513], 3272493/10^8, 258143033/10^8⟩
theorem cell3210_ok : cell3210.linearCheck = true ∨ cell3210.check = true :=
  Or.inr (by decide +kernel)

def cell3211 : QuadraticCell :=
  ⟨96, ![2, 53, 55, 85, 86], ![15, 321, 333, 513, 519], 3272493/10^8, 256989179/10^8⟩
theorem cell3211_ok : cell3211.linearCheck = true ∨ cell3211.check = true :=
  Or.inr (by decide +kernel)

def cell3212 : QuadraticCell :=
  ⟨96, ![2, 54, 54, 66, 66], ![15, 327, 327, 399, 399], 3272493/10^8, 259113531/10^8⟩
theorem cell3212_ok : cell3212.linearCheck = true ∨ cell3212.check = true :=
  Or.inr (by decide +kernel)

def cell3213 : QuadraticCell :=
  ⟨96, ![2, 54, 54, 66, 67], ![15, 327, 327, 399, 405], 3272493/10^8, 259961719/10^8⟩
theorem cell3213_ok : cell3213.linearCheck = true ∨ cell3213.check = true :=
  Or.inr (by decide +kernel)

def cell3214 : QuadraticCell :=
  ⟨96, ![2, 54, 54, 67, 67], ![15, 327, 327, 405, 405], 3272493/10^8, 260971286/10^8⟩
theorem cell3214_ok : cell3214.linearCheck = true ∨ cell3214.check = true :=
  Or.inr (by decide +kernel)

def cell3215 : QuadraticCell :=
  ⟨96, ![2, 54, 54, 84, 84], ![15, 327, 327, 507, 507], 3272493/10^8, 259983896/10^8⟩
theorem cell3215_ok : cell3215.linearCheck = true ∨ cell3215.check = true :=
  Or.inr (by decide +kernel)

def cell3216 : QuadraticCell :=
  ⟨96, ![2, 54, 54, 84, 85], ![15, 327, 327, 507, 513], 3272493/10^8, 258919311/10^8⟩
theorem cell3216_ok : cell3216.linearCheck = true ∨ cell3216.check = true :=
  Or.inr (by decide +kernel)

def cell3217 : QuadraticCell :=
  ⟨96, ![2, 54, 54, 85, 85], ![15, 327, 327, 513, 513], 3272493/10^8, 258016349/10^8⟩
theorem cell3217_ok : cell3217.linearCheck = true ∨ cell3217.check = true :=
  Or.inr (by decide +kernel)

def cell3218 : QuadraticCell :=
  ⟨96, ![2, 54, 55, 66, 66], ![15, 327, 333, 399, 399], 3272493/10^8, 264282210/10^8⟩
theorem cell3218_ok : cell3218.linearCheck = true ∨ cell3218.check = true :=
  Or.inl (by decide +kernel)

def cell3219 : QuadraticCell :=
  ⟨96, ![2, 54, 55, 66, 67], ![15, 327, 333, 399, 405], 3272493/10^8, 265228051/10^8⟩
theorem cell3219_ok : cell3219.linearCheck = true ∨ cell3219.check = true :=
  Or.inl (by decide +kernel)

def cell3220 : QuadraticCell :=
  ⟨96, ![2, 54, 55, 67, 67], ![15, 327, 333, 405, 405], 3272493/10^8, 266331362/10^8⟩
theorem cell3220_ok : cell3220.linearCheck = true ∨ cell3220.check = true :=
  Or.inl (by decide +kernel)

def cell3221 : QuadraticCell :=
  ⟨96, ![2, 54, 55, 84, 84], ![15, 327, 333, 507, 507], 3272493/10^8, 266378169/10^8⟩
theorem cell3221_ok : cell3221.linearCheck = true ∨ cell3221.check = true :=
  Or.inl (by decide +kernel)

def cell3222 : QuadraticCell :=
  ⟨96, ![2, 54, 55, 84, 85], ![15, 327, 333, 507, 513], 3272493/10^8, 265277474/10^8⟩
theorem cell3222_ok : cell3222.linearCheck = true ∨ cell3222.check = true :=
  Or.inl (by decide +kernel)

def cell3223 : QuadraticCell :=
  ⟨96, ![2, 54, 55, 85, 85], ![15, 327, 333, 513, 513], 3272493/10^8, 264334240/10^8⟩
theorem cell3223_ok : cell3223.linearCheck = true ∨ cell3223.check = true :=
  Or.inl (by decide +kernel)

def cell3224 : QuadraticCell :=
  ⟨96, ![2, 54, 55, 86, 86], ![15, 327, 333, 519, 519], 3272493/10^8, 262075974/10^8⟩
theorem cell3224_ok : cell3224.linearCheck = true ∨ cell3224.check = true :=
  Or.inl (by decide +kernel)

def cell3225 : QuadraticCell :=
  ⟨96, ![2, 54, 55, 86, 87], ![15, 327, 333, 519, 525], 3272493/10^8, 260762601/10^8⟩
theorem cell3225_ok : cell3225.linearCheck = true ∨ cell3225.check = true :=
  Or.inr (by decide +kernel)

def cell3226 : QuadraticCell :=
  ⟨96, ![2, 54, 55, 87, 87], ![15, 327, 333, 525, 525], 3272493/10^8, 259607579/10^8⟩
theorem cell3226_ok : cell3226.linearCheck = true ∨ cell3226.check = true :=
  Or.inr (by decide +kernel)

def cell3227 : QuadraticCell :=
  ⟨96, ![2, 54, 56, 86, 88], ![15, 327, 339, 519, 531], 3272493/10^8, 265459787/10^8⟩
theorem cell3227_ok : cell3227.linearCheck = true ∨ cell3227.check = true :=
  Or.inl (by decide +kernel)

def cell3228 : QuadraticCell :=
  ⟨96, ![2, 54, 56, 86, 89], ![15, 327, 339, 519, 537], 3272493/10^8, 263578813/10^8⟩
theorem cell3228_ok : cell3228.linearCheck = true ∨ cell3228.check = true :=
  Or.inl (by decide +kernel)

def cell3229 : QuadraticCell :=
  ⟨96, ![2, 54, 56, 87, 88], ![15, 327, 339, 525, 531], 3272493/10^8, 264415280/10^8⟩
theorem cell3229_ok : cell3229.linearCheck = true ∨ cell3229.check = true :=
  Or.inl (by decide +kernel)

def cell3230 : QuadraticCell :=
  ⟨96, ![2, 54, 56, 87, 89], ![15, 327, 339, 525, 537], 3272493/10^8, 262688491/10^8⟩
theorem cell3230_ok : cell3230.linearCheck = true ∨ cell3230.check = true :=
  Or.inl (by decide +kernel)

def cell3231 : QuadraticCell :=
  ⟨96, ![2, 54, 57, 86, 88], ![15, 327, 345, 519, 531], 3272493/10^8, 271849330/10^8⟩
theorem cell3231_ok : cell3231.linearCheck = true ∨ cell3231.check = true :=
  Or.inl (by decide +kernel)

def cell3232 : QuadraticCell :=
  ⟨96, ![2, 54, 57, 86, 89], ![15, 327, 345, 519, 537], 3272493/10^8, 269933565/10^8⟩
theorem cell3232_ok : cell3232.linearCheck = true ∨ cell3232.check = true :=
  Or.inl (by decide +kernel)

def cell3233 : QuadraticCell :=
  ⟨96, ![2, 54, 57, 87, 88], ![15, 327, 345, 525, 531], 3272493/10^8, 270768953/10^8⟩
theorem cell3233_ok : cell3233.linearCheck = true ∨ cell3233.check = true :=
  Or.inl (by decide +kernel)

def cell3234 : QuadraticCell :=
  ⟨96, ![2, 54, 57, 87, 89], ![15, 327, 345, 525, 537], 3272493/10^8, 269003359/10^8⟩
theorem cell3234_ok : cell3234.linearCheck = true ∨ cell3234.check = true :=
  Or.inl (by decide +kernel)

def cell3235 : QuadraticCell :=
  ⟨96, ![2, 55, 55, 66, 66], ![15, 333, 333, 399, 399], 3272493/10^8, 269510658/10^8⟩
theorem cell3235_ok : cell3235.linearCheck = true ∨ cell3235.check = true :=
  Or.inl (by decide +kernel)

def cell3236 : QuadraticCell :=
  ⟨96, ![2, 55, 55, 66, 67], ![15, 333, 333, 399, 405], 3272493/10^8, 270550154/10^8⟩
theorem cell3236_ok : cell3236.linearCheck = true ∨ cell3236.check = true :=
  Or.inl (by decide +kernel)

def cell3237 : QuadraticCell :=
  ⟨96, ![2, 55, 55, 67, 67], ![15, 333, 333, 405, 405], 3272493/10^8, 271743298/10^8⟩
theorem cell3237_ok : cell3237.linearCheck = true ∨ cell3237.check = true :=
  Or.inl (by decide +kernel)

def cell3238 : QuadraticCell :=
  ⟨96, ![2, 55, 55, 84, 84], ![15, 333, 333, 507, 507], 3272493/10^8, 272779534/10^8⟩
theorem cell3238_ok : cell3238.linearCheck = true ∨ cell3238.check = true :=
  Or.inl (by decide +kernel)

def cell3239 : QuadraticCell :=
  ⟨96, ![2, 55, 55, 84, 85], ![15, 333, 333, 507, 513], 3272493/10^8, 271644454/10^8⟩
theorem cell3239_ok : cell3239.linearCheck = true ∨ cell3239.check = true :=
  Or.inl (by decide +kernel)

def cell3240 : QuadraticCell :=
  ⟨96, ![2, 55, 55, 85, 85], ![15, 333, 333, 513, 513], 3272493/10^8, 270662867/10^8⟩
theorem cell3240_ok : cell3240.linearCheck = true ∨ cell3240.check = true :=
  Or.inl (by decide +kernel)

def cell3241 : QuadraticCell :=
  ⟨96, ![2, 55, 55, 86, 86], ![15, 333, 333, 519, 519], 3272493/10^8, 268316707/10^8⟩
theorem cell3241_ok : cell3241.linearCheck = true ∨ cell3241.check = true :=
  Or.inl (by decide +kernel)

def cell3242 : QuadraticCell :=
  ⟨96, ![2, 55, 55, 86, 87], ![15, 333, 333, 519, 525], 3272493/10^8, 266953838/10^8⟩
theorem cell3242_ok : cell3242.linearCheck = true ∨ cell3242.check = true :=
  Or.inl (by decide +kernel)

def cell3243 : QuadraticCell :=
  ⟨96, ![2, 55, 55, 87, 87], ![15, 333, 333, 525, 525], 3272493/10^8, 265745162/10^8⟩
theorem cell3243_ok : cell3243.linearCheck = true ∨ cell3243.check = true :=
  Or.inl (by decide +kernel)

def cell3244 : QuadraticCell :=
  ⟨96, ![2, 55, 56, 86, 88], ![15, 333, 339, 519, 531], 3272493/10^8, 271613687/10^8⟩
theorem cell3244_ok : cell3244.linearCheck = true ∨ cell3244.check = true :=
  Or.inl (by decide +kernel)

def cell3245 : QuadraticCell :=
  ⟨96, ![2, 55, 56, 86, 89], ![15, 333, 339, 519, 537], 3272493/10^8, 269678978/10^8⟩
theorem cell3245_ok : cell3245.linearCheck = true ∨ cell3245.check = true :=
  Or.inl (by decide +kernel)

def cell3246 : QuadraticCell :=
  ⟨96, ![2, 55, 56, 87, 88], ![15, 333, 339, 525, 531], 3272493/10^8, 270513799/10^8⟩
theorem cell3246_ok : cell3246.linearCheck = true ∨ cell3246.check = true :=
  Or.inl (by decide +kernel)

def cell3247 : QuadraticCell :=
  ⟨96, ![2, 55, 56, 87, 89], ![15, 333, 339, 525, 537], 3272493/10^8, 268729198/10^8⟩
theorem cell3247_ok : cell3247.linearCheck = true ∨ cell3247.check = true :=
  Or.inl (by decide +kernel)

def cell3248 : QuadraticCell :=
  ⟨96, ![2, 55, 57, 86, 88], ![15, 333, 345, 519, 531], 3272493/10^8, 278014506/10^8⟩
theorem cell3248_ok : cell3248.linearCheck = true ∨ cell3248.check = true :=
  Or.inl (by decide +kernel)

def cell3249 : QuadraticCell :=
  ⟨96, ![2, 55, 57, 86, 89], ![15, 333, 345, 519, 537], 3272493/10^8, 276047098/10^8⟩
theorem cell3249_ok : cell3249.linearCheck = true ∨ cell3249.check = true :=
  Or.inl (by decide +kernel)

def cell3250 : QuadraticCell :=
  ⟨96, ![2, 55, 57, 87, 88], ![15, 333, 345, 525, 531], 3272493/10^8, 276880862/10^8⟩
theorem cell3250_ok : cell3250.linearCheck = true ∨ cell3250.check = true :=
  Or.inl (by decide +kernel)

def cell3251 : QuadraticCell :=
  ⟨96, ![2, 55, 57, 87, 89], ![15, 333, 345, 525, 537], 3272493/10^8, 275059733/10^8⟩
theorem cell3251_ok : cell3251.linearCheck = true ∨ cell3251.check = true :=
  Or.inl (by decide +kernel)

def cell3252 : QuadraticCell :=
  ⟨96, ![3, 10, 10, 42, 42], ![21, 63, 63, 255, 255], 3272493/10^8, 274914251/10^8⟩
theorem cell3252_ok : cell3252.linearCheck = true ∨ cell3252.check = true :=
  Or.inl (by decide +kernel)

def cell3253 : QuadraticCell :=
  ⟨96, ![3, 10, 10, 42, 43], ![21, 63, 63, 255, 261], 3272493/10^8, 268701341/10^8⟩
theorem cell3253_ok : cell3253.linearCheck = true ∨ cell3253.check = true :=
  Or.inl (by decide +kernel)

def cell3254 : QuadraticCell :=
  ⟨96, ![3, 10, 10, 43, 43], ![21, 63, 63, 261, 261], 3272493/10^8, 262504512/10^8⟩
theorem cell3254_ok : cell3254.linearCheck = true ∨ cell3254.check = true :=
  Or.inl (by decide +kernel)

def cell3255 : QuadraticCell :=
  ⟨96, ![3, 10, 11, 42, 42], ![21, 63, 69, 255, 255], 3272493/10^8, 276339650/10^8⟩
theorem cell3255_ok : cell3255.linearCheck = true ∨ cell3255.check = true :=
  Or.inl (by decide +kernel)

def cell3256 : QuadraticCell :=
  ⟨96, ![3, 10, 11, 42, 43], ![21, 63, 69, 255, 261], 3272493/10^8, 270080258/10^8⟩
theorem cell3256_ok : cell3256.linearCheck = true ∨ cell3256.check = true :=
  Or.inl (by decide +kernel)

def cell3257 : QuadraticCell :=
  ⟨96, ![3, 10, 11, 43, 43], ![21, 63, 69, 261, 261], 3272493/10^8, 263834668/10^8⟩
theorem cell3257_ok : cell3257.linearCheck = true ∨ cell3257.check = true :=
  Or.inl (by decide +kernel)

def cell3258 : QuadraticCell :=
  ⟨96, ![3, 10, 12, 42, 44], ![21, 63, 75, 255, 267], 3272493/10^8, 265033646/10^8⟩
theorem cell3258_ok : cell3258.linearCheck = true ∨ cell3258.check = true :=
  Or.inl (by decide +kernel)

def cell3259 : QuadraticCell :=
  ⟨96, ![3, 10, 12, 42, 45], ![21, 63, 75, 255, 273], 3272493/10^8, 259058076/10^8⟩
theorem cell3259_ok : cell3259.linearCheck = true ∨ cell3259.check = true :=
  Or.inr (by decide +kernel)

def cell3260 : QuadraticCell :=
  ⟨96, ![3, 10, 12, 43, 44], ![21, 63, 75, 261, 267], 3272493/10^8, 258758190/10^8⟩
theorem cell3260_ok : cell3260.linearCheck = true ∨ cell3260.check = true :=
  Or.inr (by decide +kernel)

def cell3261 : QuadraticCell :=
  ⟨96, ![3, 10, 12, 62, 62], ![21, 63, 75, 375, 375], 3272493/10^8, 226578488/10^8⟩
theorem cell3261_ok : cell3261.linearCheck = true ∨ cell3261.check = true :=
  Or.inl (by decide +kernel)

def cell3262 : QuadraticCell :=
  ⟨96, ![3, 10, 12, 62, 63], ![21, 63, 75, 375, 381], 3272493/10^8, 232101169/10^8⟩
theorem cell3262_ok : cell3262.linearCheck = true ∨ cell3262.check = true :=
  Or.inr (by decide +kernel)

def cell3263 : QuadraticCell :=
  ⟨96, ![3, 10, 13, 42, 44], ![21, 63, 81, 255, 267], 3272493/10^8, 265824080/10^8⟩
theorem cell3263_ok : cell3263.linearCheck = true ∨ cell3263.check = true :=
  Or.inl (by decide +kernel)

def cell3264 : QuadraticCell :=
  ⟨96, ![3, 10, 13, 42, 45], ![21, 63, 81, 255, 273], 3272493/10^8, 259784282/10^8⟩
theorem cell3264_ok : cell3264.linearCheck = true ∨ cell3264.check = true :=
  Or.inr (by decide +kernel)

def cell3265 : QuadraticCell :=
  ⟨96, ![3, 10, 13, 43, 44], ![21, 63, 81, 261, 267], 3272493/10^8, 259504595/10^8⟩
theorem cell3265_ok : cell3265.linearCheck = true ∨ cell3265.check = true :=
  Or.inr (by decide +kernel)

def cell3266 : QuadraticCell :=
  ⟨96, ![3, 10, 13, 62, 62], ![21, 63, 81, 375, 375], 3272493/10^8, 221634273/10^8⟩
theorem cell3266_ok : cell3266.linearCheck = true ∨ cell3266.check = true :=
  Or.inl (by decide +kernel)

def cell3267 : QuadraticCell :=
  ⟨96, ![3, 10, 13, 62, 63], ![21, 63, 81, 375, 381], 3272493/10^8, 227090251/10^8⟩
theorem cell3267_ok : cell3267.linearCheck = true ∨ cell3267.check = true :=
  Or.inl (by decide +kernel)

def cell3268 : QuadraticCell :=
  ⟨96, ![3, 10, 13, 63, 63], ![21, 63, 81, 381, 381], 3272493/10^8, 232602357/10^8⟩
theorem cell3268_ok : cell3268.linearCheck = true ∨ cell3268.check = true :=
  Or.inr (by decide +kernel)

def cell3269 : QuadraticCell :=
  ⟨96, ![3, 10, 30, 32, 76], ![21, 63, 183, 195, 459], 3272493/10^8, 267689345/10^8⟩
theorem cell3269_ok : cell3269.linearCheck = true ∨ cell3269.check = true :=
  Or.inl (by decide +kernel)

def cell3270 : QuadraticCell :=
  ⟨96, ![3, 10, 30, 32, 77], ![21, 63, 183, 195, 465], 3272493/10^8, 273859021/10^8⟩
theorem cell3270_ok : cell3270.linearCheck = true ∨ cell3270.check = true :=
  Or.inl (by decide +kernel)

def cell3271 : QuadraticCell :=
  ⟨96, ![3, 10, 30, 33, 76], ![21, 63, 183, 201, 459], 3272493/10^8, 261168088/10^8⟩
theorem cell3271_ok : cell3271.linearCheck = true ∨ cell3271.check = true :=
  Or.inr (by decide +kernel)

def cell3272 : QuadraticCell :=
  ⟨96, ![3, 10, 30, 33, 77], ![21, 63, 183, 201, 465], 3272493/10^8, 267333542/10^8⟩
theorem cell3272_ok : cell3272.linearCheck = true ∨ cell3272.check = true :=
  Or.inl (by decide +kernel)

def cell3273 : QuadraticCell :=
  ⟨96, ![3, 10, 31, 32, 76], ![21, 63, 189, 195, 459], 3272493/10^8, 261296987/10^8⟩
theorem cell3273_ok : cell3273.linearCheck = true ∨ cell3273.check = true :=
  Or.inr (by decide +kernel)

def cell3274 : QuadraticCell :=
  ⟨96, ![3, 10, 31, 32, 77], ![21, 63, 189, 195, 465], 3272493/10^8, 267455384/10^8⟩
theorem cell3274_ok : cell3274.linearCheck = true ∨ cell3274.check = true :=
  Or.inl (by decide +kernel)

def cell3275 : QuadraticCell :=
  ⟨96, ![3, 10, 31, 33, 77], ![21, 63, 189, 201, 465], 3272493/10^8, 260932468/10^8⟩
theorem cell3275_ok : cell3275.linearCheck = true ∨ cell3275.check = true :=
  Or.inr (by decide +kernel)

def cell3276 : QuadraticCell :=
  ⟨96, ![3, 10, 32, 34, 79], ![21, 63, 195, 207, 477], 3272493/10^8, 260615548/10^8⟩
theorem cell3276_ok : cell3276.linearCheck = true ∨ cell3276.check = true :=
  Or.inr (by decide +kernel)

def cell3277 : QuadraticCell :=
  ⟨96, ![3, 11, 11, 42, 42], ![21, 69, 69, 255, 255], 3272493/10^8, 277911860/10^8⟩
theorem cell3277_ok : cell3277.linearCheck = true ∨ cell3277.check = true :=
  Or.inl (by decide +kernel)

def cell3278 : QuadraticCell :=
  ⟨96, ![3, 11, 11, 42, 43], ![21, 69, 69, 255, 261], 3272493/10^8, 271609874/10^8⟩
theorem cell3278_ok : cell3278.linearCheck = true ∨ cell3278.check = true :=
  Or.inl (by decide +kernel)

def cell3279 : QuadraticCell :=
  ⟨96, ![3, 11, 11, 43, 43], ![21, 69, 69, 261, 261], 3272493/10^8, 265319598/10^8⟩
theorem cell3279_ok : cell3279.linearCheck = true ∨ cell3279.check = true :=
  Or.inl (by decide +kernel)

def cell3280 : QuadraticCell :=
  ⟨96, ![3, 11, 12, 42, 44], ![21, 69, 75, 255, 267], 3272493/10^8, 266663253/10^8⟩
theorem cell3280_ok : cell3280.linearCheck = true ∨ cell3280.check = true :=
  Or.inl (by decide +kernel)

def cell3281 : QuadraticCell :=
  ⟨96, ![3, 11, 12, 42, 45], ![21, 69, 75, 255, 273], 3272493/10^8, 260625032/10^8⟩
theorem cell3281_ok : cell3281.linearCheck = true ∨ cell3281.check = true :=
  Or.inr (by decide +kernel)

def cell3282 : QuadraticCell :=
  ⟨96, ![3, 11, 12, 43, 44], ![21, 69, 75, 261, 267], 3272493/10^8, 260344841/10^8⟩
theorem cell3282_ok : cell3282.linearCheck = true ∨ cell3282.check = true :=
  Or.inr (by decide +kernel)

def cell3283 : QuadraticCell :=
  ⟨96, ![3, 11, 12, 62, 62], ![21, 69, 75, 375, 375], 3272493/10^8, 222242750/10^8⟩
theorem cell3283_ok : cell3283.linearCheck = true ∨ cell3283.check = true :=
  Or.inl (by decide +kernel)

def cell3284 : QuadraticCell :=
  ⟨96, ![3, 11, 12, 62, 63], ![21, 69, 75, 375, 381], 3272493/10^8, 227688947/10^8⟩
theorem cell3284_ok : cell3284.linearCheck = true ∨ cell3284.check = true :=
  Or.inl (by decide +kernel)

def cell3285 : QuadraticCell :=
  ⟨96, ![3, 11, 12, 63, 63], ![21, 69, 75, 381, 381], 3272493/10^8, 233191587/10^8⟩
theorem cell3285_ok : cell3285.linearCheck = true ∨ cell3285.check = true :=
  Or.inr (by decide +kernel)

def cell3286 : QuadraticCell :=
  ⟨96, ![3, 11, 13, 42, 44], ![21, 69, 81, 255, 267], 3272493/10^8, 267607565/10^8⟩
theorem cell3286_ok : cell3286.linearCheck = true ∨ cell3286.check = true :=
  Or.inl (by decide +kernel)

def cell3287 : QuadraticCell :=
  ⟨96, ![3, 11, 13, 42, 45], ![21, 69, 81, 255, 273], 3272493/10^8, 261509281/10^8⟩
theorem cell3287_ok : cell3287.linearCheck = true ∨ cell3287.check = true :=
  Or.inl (by decide +kernel)

def cell3288 : QuadraticCell :=
  ⟨96, ![3, 11, 13, 43, 44], ![21, 69, 81, 261, 267], 3272493/10^8, 261249269/10^8⟩
theorem cell3288_ok : cell3288.linearCheck = true ∨ cell3288.check = true :=
  Or.inr (by decide +kernel)

def cell3289 : QuadraticCell :=
  ⟨96, ![3, 11, 13, 62, 62], ![21, 69, 81, 375, 375], 3272493/10^8, 217395240/10^8⟩
theorem cell3289_ok : cell3289.linearCheck = true ∨ cell3289.check = true :=
  Or.inl (by decide +kernel)

def cell3290 : QuadraticCell :=
  ⟨96, ![3, 11, 13, 62, 63], ![21, 69, 81, 375, 381], 3272493/10^8, 222769380/10^8⟩
theorem cell3290_ok : cell3290.linearCheck = true ∨ cell3290.check = true :=
  Or.inl (by decide +kernel)

def cell3291 : QuadraticCell :=
  ⟨96, ![3, 11, 13, 63, 63], ![21, 69, 81, 381, 381], 3272493/10^8, 228204614/10^8⟩
theorem cell3291_ok : cell3291.linearCheck = true ∨ cell3291.check = true :=
  Or.inl (by decide +kernel)

def cell3292 : QuadraticCell :=
  ⟨96, ![3, 11, 30, 32, 76], ![21, 69, 183, 195, 459], 3272493/10^8, 267449616/10^8⟩
theorem cell3292_ok : cell3292.linearCheck = true ∨ cell3292.check = true :=
  Or.inl (by decide +kernel)

def cell3293 : QuadraticCell :=
  ⟨96, ![3, 11, 30, 32, 77], ![21, 69, 183, 195, 465], 3272493/10^8, 273564801/10^8⟩
theorem cell3293_ok : cell3293.linearCheck = true ∨ cell3293.check = true :=
  Or.inl (by decide +kernel)

def cell3294 : QuadraticCell :=
  ⟨96, ![3, 11, 30, 33, 76], ![21, 69, 183, 201, 459], 3272493/10^8, 260943788/10^8⟩
theorem cell3294_ok : cell3294.linearCheck = true ∨ cell3294.check = true :=
  Or.inr (by decide +kernel)

def cell3295 : QuadraticCell :=
  ⟨96, ![3, 11, 30, 33, 77], ![21, 69, 183, 201, 465], 3272493/10^8, 267053064/10^8⟩
theorem cell3295_ok : cell3295.linearCheck = true ∨ cell3295.check = true :=
  Or.inl (by decide +kernel)

def cell3296 : QuadraticCell :=
  ⟨96, ![3, 11, 31, 32, 76], ![21, 69, 189, 195, 459], 3272493/10^8, 261093839/10^8⟩
theorem cell3296_ok : cell3296.linearCheck = true ∨ cell3296.check = true :=
  Or.inr (by decide +kernel)

def cell3297 : QuadraticCell :=
  ⟨96, ![3, 11, 31, 32, 77], ![21, 69, 189, 195, 465], 3272493/10^8, 267195595/10^8⟩
theorem cell3297_ok : cell3297.linearCheck = true ∨ cell3297.check = true :=
  Or.inl (by decide +kernel)

def cell3298 : QuadraticCell :=
  ⟨96, ![3, 11, 31, 33, 77], ![21, 69, 189, 201, 465], 3272493/10^8, 260687619/10^8⟩
theorem cell3298_ok : cell3298.linearCheck = true ∨ cell3298.check = true :=
  Or.inr (by decide +kernel)

def cell3299 : QuadraticCell :=
  ⟨96, ![3, 11, 32, 34, 79], ![21, 69, 195, 207, 477], 3272493/10^8, 260317807/10^8⟩
theorem cell3299_ok : cell3299.linearCheck = true ∨ cell3299.check = true :=
  Or.inr (by decide +kernel)

def cell3300 : QuadraticCell :=
  ⟨96, ![3, 12, 12, 42, 44], ![21, 75, 75, 255, 267], 3272493/10^8, 268028115/10^8⟩
theorem cell3300_ok : cell3300.linearCheck = true ∨ cell3300.check = true :=
  Or.inl (by decide +kernel)

def cell3301 : QuadraticCell :=
  ⟨96, ![3, 12, 12, 42, 45], ![21, 75, 75, 255, 273], 3272493/10^8, 261930538/10^8⟩
theorem cell3301_ok : cell3301.linearCheck = true ∨ cell3301.check = true :=
  Or.inl (by decide +kernel)

def cell3302 : QuadraticCell :=
  ⟨96, ![3, 12, 12, 43, 44], ![21, 75, 75, 261, 267], 3272493/10^8, 261670284/10^8⟩
theorem cell3302_ok : cell3302.linearCheck = true ∨ cell3302.check = true :=
  Or.inl (by decide +kernel)

def cell3303 : QuadraticCell :=
  ⟨96, ![3, 12, 12, 43, 45], ![21, 75, 75, 261, 273], 3272493/10^8, 255587136/10^8⟩
theorem cell3303_ok : cell3303.linearCheck = true ∨ cell3303.check = true :=
  Or.inr (by decide +kernel)

def cell3304 : QuadraticCell :=
  ⟨96, ![3, 12, 12, 45, 47], ![21, 75, 75, 273, 285], 3272493/10^8, 231935348/10^8⟩
theorem cell3304_ok : cell3304.linearCheck = true ∨ cell3304.check = true :=
  Or.inr (by decide +kernel)

def cell3305 : QuadraticCell :=
  ⟨96, ![3, 12, 12, 66, 66], ![21, 75, 75, 399, 399], 3272493/10^8, 264304450/10^8⟩
theorem cell3305_ok : cell3305.linearCheck = true ∨ cell3305.check = true :=
  Or.inl (by decide +kernel)

def cell3306 : QuadraticCell :=
  ⟨96, ![3, 12, 12, 66, 67], ![21, 75, 75, 399, 405], 3272493/10^8, 270638143/10^8⟩
theorem cell3306_ok : cell3306.linearCheck = true ∨ cell3306.check = true :=
  Or.inl (by decide +kernel)

def cell3307 : QuadraticCell :=
  ⟨96, ![3, 12, 12, 67, 67], ![21, 75, 75, 405, 405], 3272493/10^8, 276981605/10^8⟩
theorem cell3307_ok : cell3307.linearCheck = true ∨ cell3307.check = true :=
  Or.inl (by decide +kernel)

def cell3308 : QuadraticCell :=
  ⟨96, ![3, 12, 13, 42, 44], ![21, 75, 81, 255, 267], 3272493/10^8, 269126455/10^8⟩
theorem cell3308_ok : cell3308.linearCheck = true ∨ cell3308.check = true :=
  Or.inl (by decide +kernel)

def cell3309 : QuadraticCell :=
  ⟨96, ![3, 12, 13, 42, 45], ![21, 75, 81, 255, 273], 3272493/10^8, 262972933/10^8⟩
theorem cell3309_ok : cell3309.linearCheck = true ∨ cell3309.check = true :=
  Or.inl (by decide +kernel)

def cell3310 : QuadraticCell :=
  ⟨96, ![3, 12, 13, 43, 44], ![21, 75, 81, 261, 267], 3272493/10^8, 262732833/10^8⟩
theorem cell3310_ok : cell3310.linearCheck = true ∨ cell3310.check = true :=
  Or.inl (by decide +kernel)

def cell3311 : QuadraticCell :=
  ⟨96, ![3, 12, 13, 43, 45], ![21, 75, 81, 261, 273], 3272493/10^8, 256591439/10^8⟩
theorem cell3311_ok : cell3311.linearCheck = true ∨ cell3311.check = true :=
  Or.inr (by decide +kernel)

def cell3312 : QuadraticCell :=
  ⟨96, ![3, 12, 13, 44, 44], ![21, 75, 81, 267, 267], 3272493/10^8, 256455360/10^8⟩
theorem cell3312_ok : cell3312.linearCheck = true ∨ cell3312.check = true :=
  Or.inr (by decide +kernel)

def cell3313 : QuadraticCell :=
  ⟨96, ![3, 12, 13, 45, 47], ![21, 75, 81, 273, 285], 3272493/10^8, 232654186/10^8⟩
theorem cell3313_ok : cell3313.linearCheck = true ∨ cell3313.check = true :=
  Or.inr (by decide +kernel)

def cell3314 : QuadraticCell :=
  ⟨96, ![3, 12, 13, 66, 66], ![21, 75, 81, 399, 399], 3272493/10^8, 259124856/10^8⟩
theorem cell3314_ok : cell3314.linearCheck = true ∨ cell3314.check = true :=
  Or.inr (by decide +kernel)

def cell3315 : QuadraticCell :=
  ⟨96, ![3, 12, 13, 66, 67], ![21, 75, 81, 399, 405], 3272493/10^8, 265433097/10^8⟩
theorem cell3315_ok : cell3315.linearCheck = true ∨ cell3315.check = true :=
  Or.inl (by decide +kernel)

def cell3316 : QuadraticCell :=
  ⟨96, ![3, 12, 13, 67, 67], ![21, 75, 81, 405, 405], 3272493/10^8, 271752480/10^8⟩
theorem cell3316_ok : cell3316.linearCheck = true ∨ cell3316.check = true :=
  Or.inl (by decide +kernel)

def cell3317 : QuadraticCell :=
  ⟨96, ![3, 12, 14, 44, 44], ![21, 75, 87, 267, 267], 3272493/10^8, 257209445/10^8⟩
theorem cell3317_ok : cell3317.linearCheck = true ∨ cell3317.check = true :=
  Or.inr (by decide +kernel)

def cell3318 : QuadraticCell :=
  ⟨96, ![3, 12, 14, 45, 47], ![21, 75, 87, 273, 285], 3272493/10^8, 233129057/10^8⟩
theorem cell3318_ok : cell3318.linearCheck = true ∨ cell3318.check = true :=
  Or.inr (by decide +kernel)

def cell3319 : QuadraticCell :=
  ⟨96, ![3, 12, 14, 66, 67], ![21, 75, 87, 399, 405], 3272493/10^8, 260032575/10^8⟩
theorem cell3319_ok : cell3319.linearCheck = true ∨ cell3319.check = true :=
  Or.inr (by decide +kernel)

def cell3320 : QuadraticCell :=
  ⟨96, ![3, 12, 14, 67, 67], ![21, 75, 87, 405, 405], 3272493/10^8, 266327849/10^8⟩
theorem cell3320_ok : cell3320.linearCheck = true ∨ cell3320.check = true :=
  Or.inl (by decide +kernel)

def cell3321 : QuadraticCell :=
  ⟨96, ![3, 12, 15, 44, 44], ![21, 75, 93, 267, 267], 3272493/10^8, 257702170/10^8⟩
theorem cell3321_ok : cell3321.linearCheck = true ∨ cell3321.check = true :=
  Or.inr (by decide +kernel)

def cell3322 : QuadraticCell :=
  ⟨96, ![3, 12, 15, 45, 47], ![21, 75, 93, 273, 285], 3272493/10^8, 233359418/10^8⟩
theorem cell3322_ok : cell3322.linearCheck = true ∨ cell3322.check = true :=
  Or.inr (by decide +kernel)

def cell3323 : QuadraticCell :=
  ⟨96, ![3, 12, 15, 67, 67], ![21, 75, 93, 405, 405], 3272493/10^8, 260719478/10^8⟩
theorem cell3323_ok : cell3323.linearCheck = true ∨ cell3323.check = true :=
  Or.inr (by decide +kernel)

def cell3324 : QuadraticCell :=
  ⟨96, ![3, 12, 32, 32, 77], ![21, 75, 195, 195, 465], 3272493/10^8, 260249086/10^8⟩
theorem cell3324_ok : cell3324.linearCheck = true ∨ cell3324.check = true :=
  Or.inr (by decide +kernel)

def cell3325 : QuadraticCell :=
  ⟨96, ![3, 12, 33, 33, 74], ![21, 75, 201, 201, 447], 3272493/10^8, 229947067/10^8⟩
theorem cell3325_ok : cell3325.linearCheck = true ∨ cell3325.check = true :=
  Or.inr (by decide +kernel)

def cell3326 : QuadraticCell :=
  ⟨96, ![3, 12, 33, 35, 76], ![21, 75, 201, 213, 459], 3272493/10^8, 228210810/10^8⟩
theorem cell3326_ok : cell3326.linearCheck = true ∨ cell3326.check = true :=
  Or.inl (by decide +kernel)

def cell3327 : QuadraticCell :=
  ⟨96, ![3, 12, 34, 34, 76], ![21, 75, 207, 207, 459], 3272493/10^8, 228234795/10^8⟩
theorem cell3327_ok : cell3327.linearCheck = true ∨ cell3327.check = true :=
  Or.inl (by decide +kernel)

def cell3328 : QuadraticCell :=
  ⟨96, ![3, 12, 34, 35, 76], ![21, 75, 207, 213, 459], 3272493/10^8, 221692959/10^8⟩
theorem cell3328_ok : cell3328.linearCheck = true ∨ cell3328.check = true :=
  Or.inl (by decide +kernel)

def cell3329 : QuadraticCell :=
  ⟨96, ![3, 12, 34, 35, 77], ![21, 75, 207, 213, 465], 3272493/10^8, 227689734/10^8⟩
theorem cell3329_ok : cell3329.linearCheck = true ∨ cell3329.check = true :=
  Or.inl (by decide +kernel)

def cell3330 : QuadraticCell :=
  ⟨96, ![3, 12, 35, 35, 76], ![21, 75, 213, 213, 459], 3272493/10^8, 215151243/10^8⟩
theorem cell3330_ok : cell3330.linearCheck = true ∨ cell3330.check = true :=
  Or.inl (by decide +kernel)

def cell3331 : QuadraticCell :=
  ⟨96, ![3, 12, 35, 35, 77], ![21, 75, 213, 213, 465], 3272493/10^8, 221146514/10^8⟩
theorem cell3331_ok : cell3331.linearCheck = true ∨ cell3331.check = true :=
  Or.inl (by decide +kernel)

def cell3332 : QuadraticCell :=
  ⟨96, ![3, 12, 35, 35, 78], ![21, 75, 213, 213, 471], 3272493/10^8, 227324183/10^8⟩
theorem cell3332_ok : cell3332.linearCheck = true ∨ cell3332.check = true :=
  Or.inl (by decide +kernel)

def cell3333 : QuadraticCell :=
  ⟨96, ![3, 13, 13, 42, 44], ![21, 81, 81, 255, 267], 3272493/10^8, 270378753/10^8⟩
theorem cell3333_ok : cell3333.linearCheck = true ∨ cell3333.check = true :=
  Or.inl (by decide +kernel)

def cell3334 : QuadraticCell :=
  ⟨96, ![3, 13, 13, 42, 45], ![21, 81, 81, 255, 273], 3272493/10^8, 264173358/10^8⟩
theorem cell3334_ok : cell3334.linearCheck = true ∨ cell3334.check = true :=
  Or.inl (by decide +kernel)

def cell3335 : QuadraticCell :=
  ⟨96, ![3, 13, 13, 43, 44], ![21, 81, 81, 261, 267], 3272493/10^8, 263953383/10^8⟩
theorem cell3335_ok : cell3335.linearCheck = true ∨ cell3335.check = true :=
  Or.inl (by decide +kernel)

def cell3336 : QuadraticCell :=
  ⟨96, ![3, 13, 13, 43, 45], ![21, 81, 81, 261, 273], 3272493/10^8, 257758010/10^8⟩
theorem cell3336_ok : cell3336.linearCheck = true ∨ cell3336.check = true :=
  Or.inr (by decide +kernel)

def cell3337 : QuadraticCell :=
  ⟨96, ![3, 13, 13, 44, 44], ![21, 81, 81, 267, 267], 3272493/10^8, 257632141/10^8⟩
theorem cell3337_ok : cell3337.linearCheck = true ∨ cell3337.check = true :=
  Or.inr (by decide +kernel)

def cell3338 : QuadraticCell :=
  ⟨96, ![3, 13, 13, 45, 47], ![21, 81, 81, 273, 285], 3272493/10^8, 233554230/10^8⟩
theorem cell3338_ok : cell3338.linearCheck = true ∨ cell3338.check = true :=
  Or.inr (by decide +kernel)

def cell3339 : QuadraticCell :=
  ⟨96, ![3, 13, 13, 64, 64], ![21, 81, 81, 387, 387], 3272493/10^8, 229988869/10^8⟩
theorem cell3339_ok : cell3339.linearCheck = true ∨ cell3339.check = true :=
  Or.inr (by decide +kernel)

def cell3340 : QuadraticCell :=
  ⟨96, ![3, 13, 13, 66, 67], ![21, 81, 81, 399, 405], 3272493/10^8, 260288488/10^8⟩
theorem cell3340_ok : cell3340.linearCheck = true ∨ cell3340.check = true :=
  Or.inr (by decide +kernel)

def cell3341 : QuadraticCell :=
  ⟨96, ![3, 13, 13, 67, 67], ![21, 81, 81, 405, 405], 3272493/10^8, 266581422/10^8⟩
theorem cell3341_ok : cell3341.linearCheck = true ∨ cell3341.check = true :=
  Or.inl (by decide +kernel)

def cell3342 : QuadraticCell :=
  ⟨96, ![3, 13, 14, 44, 44], ![21, 81, 87, 267, 267], 3272493/10^8, 258548112/10^8⟩
theorem cell3342_ok : cell3342.linearCheck = true ∨ cell3342.check = true :=
  Or.inr (by decide +kernel)

def cell3343 : QuadraticCell :=
  ⟨96, ![3, 13, 14, 45, 47], ![21, 81, 87, 273, 285], 3272493/10^8, 234209788/10^8⟩
theorem cell3343_ok : cell3343.linearCheck = true ∨ cell3343.check = true :=
  Or.inr (by decide +kernel)

def cell3344 : QuadraticCell :=
  ⟨96, ![3, 13, 14, 67, 67], ![21, 81, 87, 405, 405], 3272493/10^8, 261212992/10^8⟩
theorem cell3344_ok : cell3344.linearCheck = true ∨ cell3344.check = true :=
  Or.inr (by decide +kernel)

def cell3345 : QuadraticCell :=
  ⟨96, ![3, 13, 15, 44, 44], ![21, 81, 93, 267, 267], 3272493/10^8, 259202134/10^8⟩
theorem cell3345_ok : cell3345.linearCheck = true ∨ cell3345.check = true :=
  Or.inr (by decide +kernel)

def cell3346 : QuadraticCell :=
  ⟨96, ![3, 13, 15, 45, 47], ![21, 81, 93, 273, 285], 3272493/10^8, 234620110/10^8⟩
theorem cell3346_ok : cell3346.linearCheck = true ∨ cell3346.check = true :=
  Or.inr (by decide +kernel)

def cell3347 : QuadraticCell :=
  ⟨96, ![3, 13, 32, 32, 77], ![21, 81, 195, 195, 465], 3272493/10^8, 259487710/10^8⟩
theorem cell3347_ok : cell3347.linearCheck = true ∨ cell3347.check = true :=
  Or.inr (by decide +kernel)

def cell3348 : QuadraticCell :=
  ⟨96, ![3, 13, 33, 33, 74], ![21, 81, 201, 201, 447], 3272493/10^8, 229492503/10^8⟩
theorem cell3348_ok : cell3348.linearCheck = true ∨ cell3348.check = true :=
  Or.inr (by decide +kernel)

def cell3349 : QuadraticCell :=
  ⟨96, ![3, 13, 33, 35, 76], ![21, 81, 201, 213, 459], 3272493/10^8, 227595033/10^8⟩
theorem cell3349_ok : cell3349.linearCheck = true ∨ cell3349.check = true :=
  Or.inl (by decide +kernel)

def cell3350 : QuadraticCell :=
  ⟨96, ![3, 13, 34, 34, 76], ![21, 81, 207, 207, 459], 3272493/10^8, 227631228/10^8⟩
theorem cell3350_ok : cell3350.linearCheck = true ∨ cell3350.check = true :=
  Or.inl (by decide +kernel)

def cell3351 : QuadraticCell :=
  ⟨96, ![3, 13, 34, 35, 76], ![21, 81, 207, 213, 459], 3272493/10^8, 221096814/10^8⟩
theorem cell3351_ok : cell3351.linearCheck = true ∨ cell3351.check = true :=
  Or.inl (by decide +kernel)

def cell3352 : QuadraticCell :=
  ⟨96, ![3, 13, 34, 35, 77], ![21, 81, 207, 213, 465], 3272493/10^8, 227015036/10^8⟩
theorem cell3352_ok : cell3352.linearCheck = true ∨ cell3352.check = true :=
  Or.inl (by decide +kernel)

def cell3353 : QuadraticCell :=
  ⟨96, ![3, 13, 35, 35, 76], ![21, 81, 213, 213, 459], 3272493/10^8, 214562973/10^8⟩
theorem cell3353_ok : cell3353.linearCheck = true ∨ cell3353.check = true :=
  Or.inl (by decide +kernel)

def cell3354 : QuadraticCell :=
  ⟨96, ![3, 13, 35, 35, 77], ![21, 81, 213, 213, 465], 3272493/10^8, 220477144/10^8⟩
theorem cell3354_ok : cell3354.linearCheck = true ∨ cell3354.check = true :=
  Or.inl (by decide +kernel)

def cell3355 : QuadraticCell :=
  ⟨96, ![3, 13, 35, 35, 78], ![21, 81, 213, 213, 471], 3272493/10^8, 226589487/10^8⟩
theorem cell3355_ok : cell3355.linearCheck = true ∨ cell3355.check = true :=
  Or.inl (by decide +kernel)

def cell3356 : QuadraticCell :=
  ⟨96, ![3, 14, 14, 46, 46], ![21, 87, 87, 279, 279], 3272493/10^8, 234873679/10^8⟩
theorem cell3356_ok : cell3356.linearCheck = true ∨ cell3356.check = true :=
  Or.inr (by decide +kernel)

def cell3357 : QuadraticCell :=
  ⟨96, ![3, 14, 14, 46, 47], ![21, 87, 87, 279, 285], 3272493/10^8, 228985814/10^8⟩
theorem cell3357_ok : cell3357.linearCheck = true ∨ cell3357.check = true :=
  Or.inr (by decide +kernel)

def cell3358 : QuadraticCell :=
  ⟨96, ![3, 14, 14, 47, 47], ![21, 87, 87, 285, 285], 3272493/10^8, 223134498/10^8⟩
theorem cell3358_ok : cell3358.linearCheck = true ∨ cell3358.check = true :=
  Or.inl (by decide +kernel)

def cell3359 : QuadraticCell :=
  ⟨96, ![3, 14, 14, 64, 64], ![21, 87, 87, 387, 387], 3272493/10^8, 219783869/10^8⟩
theorem cell3359_ok : cell3359.linearCheck = true ∨ cell3359.check = true :=
  Or.inl (by decide +kernel)

def cell3360 : QuadraticCell :=
  ⟨96, ![3, 14, 14, 64, 65], ![21, 87, 87, 387, 393], 3272493/10^8, 225552638/10^8⟩
theorem cell3360_ok : cell3360.linearCheck = true ∨ cell3360.check = true :=
  Or.inl (by decide +kernel)

def cell3361 : QuadraticCell :=
  ⟨96, ![3, 14, 14, 65, 65], ![21, 87, 87, 393, 393], 3272493/10^8, 231362658/10^8⟩
theorem cell3361_ok : cell3361.linearCheck = true ∨ cell3361.check = true :=
  Or.inr (by decide +kernel)

def cell3362 : QuadraticCell :=
  ⟨96, ![3, 14, 15, 46, 47], ![21, 87, 93, 279, 285], 3272493/10^8, 229509161/10^8⟩
theorem cell3362_ok : cell3362.linearCheck = true ∨ cell3362.check = true :=
  Or.inr (by decide +kernel)

def cell3363 : QuadraticCell :=
  ⟨96, ![3, 14, 15, 47, 47], ![21, 87, 93, 285, 285], 3272493/10^8, 223575791/10^8⟩
theorem cell3363_ok : cell3363.linearCheck = true ∨ cell3363.check = true :=
  Or.inl (by decide +kernel)

def cell3364 : QuadraticCell :=
  ⟨96, ![3, 14, 15, 64, 64], ![21, 87, 93, 387, 387], 3272493/10^8, 214529036/10^8⟩
theorem cell3364_ok : cell3364.linearCheck = true ∨ cell3364.check = true :=
  Or.inl (by decide +kernel)

def cell3365 : QuadraticCell :=
  ⟨96, ![3, 14, 15, 64, 65], ![21, 87, 93, 387, 393], 3272493/10^8, 220242686/10^8⟩
theorem cell3365_ok : cell3365.linearCheck = true ∨ cell3365.check = true :=
  Or.inl (by decide +kernel)

def cell3366 : QuadraticCell :=
  ⟨96, ![3, 14, 15, 65, 65], ![21, 87, 93, 393, 393], 3272493/10^8, 226001365/10^8⟩
theorem cell3366_ok : cell3366.linearCheck = true ∨ cell3366.check = true :=
  Or.inl (by decide +kernel)

def cell3367 : QuadraticCell :=
  ⟨96, ![3, 14, 32, 34, 74], ![21, 87, 195, 207, 447], 3272493/10^8, 228710873/10^8⟩
theorem cell3367_ok : cell3367.linearCheck = true ∨ cell3367.check = true :=
  Or.inr (by decide +kernel)

def cell3368 : QuadraticCell :=
  ⟨96, ![3, 14, 32, 35, 74], ![21, 87, 195, 213, 447], 3272493/10^8, 222202175/10^8⟩
theorem cell3368_ok : cell3368.linearCheck = true ∨ cell3368.check = true :=
  Or.inl (by decide +kernel)

def cell3369 : QuadraticCell :=
  ⟨96, ![3, 14, 32, 35, 75], ![21, 87, 195, 213, 453], 3272493/10^8, 227527089/10^8⟩
theorem cell3369_ok : cell3369.linearCheck = true ∨ cell3369.check = true :=
  Or.inl (by decide +kernel)

def cell3370 : QuadraticCell :=
  ⟨96, ![3, 14, 33, 34, 74], ![21, 87, 201, 207, 447], 3272493/10^8, 222349105/10^8⟩
theorem cell3370_ok : cell3370.linearCheck = true ∨ cell3370.check = true :=
  Or.inl (by decide +kernel)

def cell3371 : QuadraticCell :=
  ⟨96, ![3, 14, 33, 34, 75], ![21, 87, 201, 207, 453], 3272493/10^8, 227659701/10^8⟩
theorem cell3371_ok : cell3371.linearCheck = true ∨ cell3371.check = true :=
  Or.inl (by decide +kernel)

def cell3372 : QuadraticCell :=
  ⟨96, ![3, 14, 33, 35, 74], ![21, 87, 201, 213, 447], 3272493/10^8, 215845264/10^8⟩
theorem cell3372_ok : cell3372.linearCheck = true ∨ cell3372.check = true :=
  Or.inl (by decide +kernel)

def cell3373 : QuadraticCell :=
  ⟨96, ![3, 14, 33, 35, 75], ![21, 87, 201, 213, 453], 3272493/10^8, 221144351/10^8⟩
theorem cell3373_ok : cell3373.linearCheck = true ∨ cell3373.check = true :=
  Or.inl (by decide +kernel)

def cell3374 : QuadraticCell :=
  ⟨96, ![3, 14, 34, 34, 76], ![21, 87, 207, 207, 459], 3272493/10^8, 226787828/10^8⟩
theorem cell3374_ok : cell3374.linearCheck = true ∨ cell3374.check = true :=
  Or.inl (by decide +kernel)

def cell3375 : QuadraticCell :=
  ⟨96, ![3, 14, 34, 34, 77], ![21, 87, 207, 207, 465], 3272493/10^8, 232629077/10^8⟩
theorem cell3375_ok : cell3375.linearCheck = true ∨ cell3375.check = true :=
  Or.inr (by decide +kernel)

def cell3376 : QuadraticCell :=
  ⟨96, ![3, 14, 34, 35, 76], ![21, 87, 207, 213, 459], 3272493/10^8, 220266321/10^8⟩
theorem cell3376_ok : cell3376.linearCheck = true ∨ cell3376.check = true :=
  Or.inl (by decide +kernel)

def cell3377 : QuadraticCell :=
  ⟨96, ![3, 14, 34, 35, 77], ![21, 87, 207, 213, 465], 3272493/10^8, 226101077/10^8⟩
theorem cell3377_ok : cell3377.linearCheck = true ∨ cell3377.check = true :=
  Or.inl (by decide +kernel)

def cell3378 : QuadraticCell :=
  ⟨96, ![3, 14, 34, 35, 78], ![21, 87, 207, 213, 471], 3272493/10^8, 232147794/10^8⟩
theorem cell3378_ok : cell3378.linearCheck = true ∨ cell3378.check = true :=
  Or.inr (by decide +kernel)

def cell3379 : QuadraticCell :=
  ⟨96, ![3, 14, 35, 35, 76], ![21, 87, 213, 213, 459], 3272493/10^8, 213746177/10^8⟩
theorem cell3379_ok : cell3379.linearCheck = true ∨ cell3379.check = true :=
  Or.inl (by decide +kernel)

def cell3380 : QuadraticCell :=
  ⟨96, ![3, 14, 35, 35, 77], ![21, 87, 213, 213, 465], 3272493/10^8, 219574018/10^8⟩
theorem cell3380_ok : cell3380.linearCheck = true ∨ cell3380.check = true :=
  Or.inl (by decide +kernel)

def cell3381 : QuadraticCell :=
  ⟨96, ![3, 14, 35, 35, 78], ![21, 87, 213, 213, 471], 3272493/10^8, 225615940/10^8⟩
theorem cell3381_ok : cell3381.linearCheck = true ∨ cell3381.check = true :=
  Or.inl (by decide +kernel)

def cell3382 : QuadraticCell :=
  ⟨96, ![3, 14, 35, 35, 79], ![21, 87, 213, 213, 477], 3272493/10^8, 231830368/10^8⟩
theorem cell3382_ok : cell3382.linearCheck = true ∨ cell3382.check = true :=
  Or.inr (by decide +kernel)

def cell3383 : QuadraticCell :=
  ⟨96, ![3, 15, 15, 46, 47], ![21, 93, 93, 279, 285], 3272493/10^8, 230217397/10^8⟩
theorem cell3383_ok : cell3383.linearCheck = true ∨ cell3383.check = true :=
  Or.inr (by decide +kernel)

def cell3384 : QuadraticCell :=
  ⟨96, ![3, 15, 15, 47, 47], ![21, 93, 93, 285, 285], 3272493/10^8, 224207288/10^8⟩
theorem cell3384_ok : cell3384.linearCheck = true ∨ cell3384.check = true :=
  Or.inl (by decide +kernel)

def cell3385 : QuadraticCell :=
  ⟨96, ![3, 15, 15, 64, 64], ![21, 93, 93, 387, 387], 3272493/10^8, 209346863/10^8⟩
theorem cell3385_ok : cell3385.linearCheck = true ∨ cell3385.check = true :=
  Or.inl (by decide +kernel)

def cell3386 : QuadraticCell :=
  ⟨96, ![3, 15, 15, 64, 65], ![21, 93, 93, 387, 393], 3272493/10^8, 215000772/10^8⟩
theorem cell3386_ok : cell3386.linearCheck = true ∨ cell3386.check = true :=
  Or.inl (by decide +kernel)

def cell3387 : QuadraticCell :=
  ⟨96, ![3, 15, 15, 65, 65], ![21, 93, 93, 393, 393], 3272493/10^8, 220703869/10^8⟩
theorem cell3387_ok : cell3387.linearCheck = true ∨ cell3387.check = true :=
  Or.inl (by decide +kernel)

def cell3388 : QuadraticCell :=
  ⟨96, ![3, 15, 32, 34, 74], ![21, 93, 195, 207, 447], 3272493/10^8, 227762286/10^8⟩
theorem cell3388_ok : cell3388.linearCheck = true ∨ cell3388.check = true :=
  Or.inl (by decide +kernel)

def cell3389 : QuadraticCell :=
  ⟨96, ![3, 15, 32, 35, 74], ![21, 93, 195, 213, 447], 3272493/10^8, 221275774/10^8⟩
theorem cell3389_ok : cell3389.linearCheck = true ∨ cell3389.check = true :=
  Or.inl (by decide +kernel)

def cell3390 : QuadraticCell :=
  ⟨96, ![3, 15, 32, 35, 75], ![21, 93, 195, 213, 453], 3272493/10^8, 226488806/10^8⟩
theorem cell3390_ok : cell3390.linearCheck = true ∨ cell3390.check = true :=
  Or.inl (by decide +kernel)

def cell3391 : QuadraticCell :=
  ⟨96, ![3, 15, 33, 34, 74], ![21, 93, 201, 207, 447], 3272493/10^8, 221447272/10^8⟩
theorem cell3391_ok : cell3391.linearCheck = true ∨ cell3391.check = true :=
  Or.inl (by decide +kernel)

def cell3392 : QuadraticCell :=
  ⟨96, ![3, 15, 33, 34, 75], ![21, 93, 201, 207, 453], 3272493/10^8, 226645429/10^8⟩
theorem cell3392_ok : cell3392.linearCheck = true ∨ cell3392.check = true :=
  Or.inl (by decide +kernel)

def cell3393 : QuadraticCell :=
  ⟨96, ![3, 15, 33, 35, 74], ![21, 93, 201, 213, 447], 3272493/10^8, 214967704/10^8⟩
theorem cell3393_ok : cell3393.linearCheck = true ∨ cell3393.check = true :=
  Or.inl (by decide +kernel)

def cell3394 : QuadraticCell :=
  ⟨96, ![3, 15, 33, 35, 75], ![21, 93, 201, 213, 453], 3272493/10^8, 220150405/10^8⟩
theorem cell3394_ok : cell3394.linearCheck = true ∨ cell3394.check = true :=
  Or.inl (by decide +kernel)

def cell3395 : QuadraticCell :=
  ⟨96, ![3, 15, 34, 34, 76], ![21, 93, 207, 207, 459], 3272493/10^8, 225705539/10^8⟩
theorem cell3395_ok : cell3395.linearCheck = true ∨ cell3395.check = true :=
  Or.inl (by decide +kernel)

def cell3396 : QuadraticCell :=
  ⟨96, ![3, 15, 34, 34, 77], ![21, 93, 207, 207, 465], 3272493/10^8, 231461494/10^8⟩
theorem cell3396_ok : cell3396.linearCheck = true ∨ cell3396.check = true :=
  Or.inr (by decide +kernel)

def cell3397 : QuadraticCell :=
  ⟨96, ![3, 15, 34, 35, 76], ![21, 93, 207, 213, 459], 3272493/10^8, 219202394/10^8⟩
theorem cell3397_ok : cell3397.linearCheck = true ∨ cell3397.check = true :=
  Or.inl (by decide +kernel)

def cell3398 : QuadraticCell :=
  ⟨96, ![3, 15, 34, 35, 77], ![21, 93, 207, 213, 465], 3272493/10^8, 224948879/10^8⟩
theorem cell3398_ok : cell3398.linearCheck = true ∨ cell3398.check = true :=
  Or.inl (by decide +kernel)

def cell3399 : QuadraticCell :=
  ⟨96, ![3, 15, 34, 35, 78], ![21, 93, 207, 213, 471], 3272493/10^8, 230922755/10^8⟩
theorem cell3399_ok : cell3399.linearCheck = true ∨ cell3399.check = true :=
  Or.inr (by decide +kernel)

def cell3400 : QuadraticCell :=
  ⟨96, ![3, 15, 35, 35, 76], ![21, 93, 213, 213, 459], 3272493/10^8, 212701744/10^8⟩
theorem cell3400_ok : cell3400.linearCheck = true ∨ cell3400.check = true :=
  Or.inl (by decide +kernel)

def cell3401 : QuadraticCell :=
  ⟨96, ![3, 15, 35, 35, 77], ![21, 93, 213, 213, 465], 3272493/10^8, 218438130/10^8⟩
theorem cell3401_ok : cell3401.linearCheck = true ∨ cell3401.check = true :=
  Or.inl (by decide +kernel)

def cell3402 : QuadraticCell :=
  ⟨96, ![3, 15, 35, 35, 78], ![21, 93, 213, 213, 471], 3272493/10^8, 224404633/10^8⟩
theorem cell3402_ok : cell3402.linearCheck = true ∨ cell3402.check = true :=
  Or.inl (by decide +kernel)

def cell3403 : QuadraticCell :=
  ⟨96, ![3, 15, 35, 35, 79], ![21, 93, 213, 213, 477], 3272493/10^8, 230558853/10^8⟩
theorem cell3403_ok : cell3403.linearCheck = true ∨ cell3403.check = true :=
  Or.inr (by decide +kernel)

def cell3404 : QuadraticCell :=
  ⟨96, ![3, 18, 64, 66, 84], ![21, 111, 387, 399, 507], 3272493/10^8, 260283990/10^8⟩
theorem cell3404_ok : cell3404.linearCheck = true ∨ cell3404.check = true :=
  Or.inr (by decide +kernel)

def cell3405 : QuadraticCell :=
  ⟨96, ![3, 18, 64, 66, 85], ![21, 111, 387, 399, 513], 3272493/10^8, 261533808/10^8⟩
theorem cell3405_ok : cell3405.linearCheck = true ∨ cell3405.check = true :=
  Or.inl (by decide +kernel)

def cell3406 : QuadraticCell :=
  ⟨96, ![3, 18, 64, 67, 84], ![21, 111, 387, 405, 507], 3272493/10^8, 266683713/10^8⟩
theorem cell3406_ok : cell3406.linearCheck = true ∨ cell3406.check = true :=
  Or.inl (by decide +kernel)

def cell3407 : QuadraticCell :=
  ⟨96, ![3, 18, 64, 67, 85], ![21, 111, 387, 405, 513], 3272493/10^8, 267964837/10^8⟩
theorem cell3407_ok : cell3407.linearCheck = true ∨ cell3407.check = true :=
  Or.inl (by decide +kernel)

def cell3408 : QuadraticCell :=
  ⟨96, ![3, 18, 65, 66, 84], ![21, 111, 393, 399, 507], 3272493/10^8, 266806383/10^8⟩
theorem cell3408_ok : cell3408.linearCheck = true ∨ cell3408.check = true :=
  Or.inl (by decide +kernel)

def cell3409 : QuadraticCell :=
  ⟨96, ![3, 18, 65, 66, 85], ![21, 111, 393, 399, 513], 3272493/10^8, 268067135/10^8⟩
theorem cell3409_ok : cell3409.linearCheck = true ∨ cell3409.check = true :=
  Or.inl (by decide +kernel)

def cell3410 : QuadraticCell :=
  ⟨96, ![3, 18, 65, 67, 84], ![21, 111, 393, 405, 507], 3272493/10^8, 273208718/10^8⟩
theorem cell3410_ok : cell3410.linearCheck = true ∨ cell3410.check = true :=
  Or.inl (by decide +kernel)

def cell3411 : QuadraticCell :=
  ⟨96, ![3, 18, 65, 67, 85], ![21, 111, 393, 405, 513], 3272493/10^8, 274499764/10^8⟩
theorem cell3411_ok : cell3411.linearCheck = true ∨ cell3411.check = true :=
  Or.inl (by decide +kernel)

def cell3412 : QuadraticCell :=
  ⟨96, ![3, 19, 64, 67, 84], ![21, 117, 387, 405, 507], 3272493/10^8, 260283990/10^8⟩
theorem cell3412_ok : cell3412.linearCheck = true ∨ cell3412.check = true :=
  Or.inr (by decide +kernel)

def cell3413 : QuadraticCell :=
  ⟨96, ![3, 19, 64, 67, 85], ![21, 117, 387, 405, 513], 3272493/10^8, 261533808/10^8⟩
theorem cell3413_ok : cell3413.linearCheck = true ∨ cell3413.check = true :=
  Or.inl (by decide +kernel)

def cell3414 : QuadraticCell :=
  ⟨96, ![3, 19, 65, 66, 84], ![21, 117, 393, 399, 507], 3272493/10^8, 260411082/10^8⟩
theorem cell3414_ok : cell3414.linearCheck = true ∨ cell3414.check = true :=
  Or.inr (by decide +kernel)

def cell3415 : QuadraticCell :=
  ⟨96, ![3, 19, 65, 66, 85], ![21, 117, 393, 399, 513], 3272493/10^8, 261640020/10^8⟩
theorem cell3415_ok : cell3415.linearCheck = true ∨ cell3415.check = true :=
  Or.inl (by decide +kernel)

def cell3416 : QuadraticCell :=
  ⟨96, ![3, 19, 65, 67, 84], ![21, 117, 393, 405, 507], 3272493/10^8, 266806383/10^8⟩
theorem cell3416_ok : cell3416.linearCheck = true ∨ cell3416.check = true :=
  Or.inl (by decide +kernel)

def cell3417 : QuadraticCell :=
  ⟨96, ![3, 19, 65, 67, 85], ![21, 117, 393, 405, 513], 3272493/10^8, 268067135/10^8⟩
theorem cell3417_ok : cell3417.linearCheck = true ∨ cell3417.check = true :=
  Or.inl (by decide +kernel)

def cell3418 : QuadraticCell :=
  ⟨96, ![3, 20, 30, 32, 52], ![21, 123, 183, 195, 315], 3272493/10^8, 268789442/10^8⟩
theorem cell3418_ok : cell3418.linearCheck = true ∨ cell3418.check = true :=
  Or.inl (by decide +kernel)

def cell3419 : QuadraticCell :=
  ⟨96, ![3, 20, 30, 32, 53], ![21, 123, 183, 195, 321], 3272493/10^8, 262884563/10^8⟩
theorem cell3419_ok : cell3419.linearCheck = true ∨ cell3419.check = true :=
  Or.inl (by decide +kernel)

def cell3420 : QuadraticCell :=
  ⟨96, ![3, 20, 30, 33, 52], ![21, 123, 183, 201, 315], 3272493/10^8, 264610440/10^8⟩
theorem cell3420_ok : cell3420.linearCheck = true ∨ cell3420.check = true :=
  Or.inl (by decide +kernel)

def cell3421 : QuadraticCell :=
  ⟨96, ![3, 20, 30, 33, 53], ![21, 123, 183, 201, 321], 3272493/10^8, 258653011/10^8⟩
theorem cell3421_ok : cell3421.linearCheck = true ∨ cell3421.check = true :=
  Or.inr (by decide +kernel)

def cell3422 : QuadraticCell :=
  ⟨96, ![3, 20, 31, 32, 52], ![21, 123, 189, 195, 315], 3272493/10^8, 265308667/10^8⟩
theorem cell3422_ok : cell3422.linearCheck = true ∨ cell3422.check = true :=
  Or.inl (by decide +kernel)

def cell3423 : QuadraticCell :=
  ⟨96, ![3, 20, 31, 32, 53], ![21, 123, 189, 195, 321], 3272493/10^8, 259346094/10^8⟩
theorem cell3423_ok : cell3423.linearCheck = true ∨ cell3423.check = true :=
  Or.inr (by decide +kernel)

def cell3424 : QuadraticCell :=
  ⟨96, ![3, 20, 31, 33, 52], ![21, 123, 189, 201, 315], 3272493/10^8, 261236521/10^8⟩
theorem cell3424_ok : cell3424.linearCheck = true ∨ cell3424.check = true :=
  Or.inr (by decide +kernel)

def cell3425 : QuadraticCell :=
  ⟨96, ![3, 20, 32, 32, 52], ![21, 123, 195, 195, 315], 3272493/10^8, 261582862/10^8⟩
theorem cell3425_ok : cell3425.linearCheck = true ∨ cell3425.check = true :=
  Or.inl (by decide +kernel)

def cell3426 : QuadraticCell :=
  ⟨96, ![3, 20, 32, 33, 52], ![21, 123, 195, 201, 315], 3272493/10^8, 257617711/10^8⟩
theorem cell3426_ok : cell3426.linearCheck = true ∨ cell3426.check = true :=
  Or.inr (by decide +kernel)

def cell3427 : QuadraticCell :=
  ⟨96, ![3, 20, 32, 34, 50], ![21, 123, 195, 207, 303], 3272493/10^8, 266077562/10^8⟩
theorem cell3427_ok : cell3427.linearCheck = true ∨ cell3427.check = true :=
  Or.inl (by decide +kernel)

def cell3428 : QuadraticCell :=
  ⟨96, ![3, 20, 32, 34, 51], ![21, 123, 195, 207, 309], 3272493/10^8, 259689361/10^8⟩
theorem cell3428_ok : cell3428.linearCheck = true ∨ cell3428.check = true :=
  Or.inr (by decide +kernel)

def cell3429 : QuadraticCell :=
  ⟨96, ![3, 20, 32, 35, 50], ![21, 123, 195, 213, 303], 3272493/10^8, 261712537/10^8⟩
theorem cell3429_ok : cell3429.linearCheck = true ∨ cell3429.check = true :=
  Or.inl (by decide +kernel)

def cell3430 : QuadraticCell :=
  ⟨96, ![3, 20, 32, 35, 55], ![21, 123, 195, 213, 333], 3272493/10^8, 231111829/10^8⟩
theorem cell3430_ok : cell3430.linearCheck = true ∨ cell3430.check = true :=
  Or.inr (by decide +kernel)

def cell3431 : QuadraticCell :=
  ⟨96, ![3, 20, 33, 34, 50], ![21, 123, 201, 207, 303], 3272493/10^8, 262391615/10^8⟩
theorem cell3431_ok : cell3431.linearCheck = true ∨ cell3431.check = true :=
  Or.inl (by decide +kernel)

def cell3432 : QuadraticCell :=
  ⟨96, ![3, 20, 33, 34, 55], ![21, 123, 201, 207, 333], 3272493/10^8, 231766632/10^8⟩
theorem cell3432_ok : cell3432.linearCheck = true ∨ cell3432.check = true :=
  Or.inr (by decide +kernel)

def cell3433 : QuadraticCell :=
  ⟨96, ![3, 20, 33, 35, 50], ![21, 123, 201, 213, 303], 3272493/10^8, 258128752/10^8⟩
theorem cell3433_ok : cell3433.linearCheck = true ∨ cell3433.check = true :=
  Or.inr (by decide +kernel)

def cell3434 : QuadraticCell :=
  ⟨96, ![3, 20, 33, 35, 54], ![21, 123, 201, 213, 327], 3272493/10^8, 233108072/10^8⟩
theorem cell3434_ok : cell3434.linearCheck = true ∨ cell3434.check = true :=
  Or.inr (by decide +kernel)

def cell3435 : QuadraticCell :=
  ⟨96, ![3, 20, 33, 35, 55], ![21, 123, 201, 213, 333], 3272493/10^8, 227288439/10^8⟩
theorem cell3435_ok : cell3435.linearCheck = true ∨ cell3435.check = true :=
  Or.inl (by decide +kernel)

def cell3436 : QuadraticCell :=
  ⟨96, ![3, 20, 34, 34, 55], ![21, 123, 207, 207, 333], 3272493/10^8, 227613205/10^8⟩
theorem cell3436_ok : cell3436.linearCheck = true ∨ cell3436.check = true :=
  Or.inl (by decide +kernel)

def cell3437 : QuadraticCell :=
  ⟨96, ![3, 20, 34, 35, 54], ![21, 123, 207, 213, 327], 3272493/10^8, 229129056/10^8⟩
theorem cell3437_ok : cell3437.linearCheck = true ∨ cell3437.check = true :=
  Or.inr (by decide +kernel)

def cell3438 : QuadraticCell :=
  ⟨96, ![3, 20, 34, 35, 55], ![21, 123, 207, 213, 333], 3272493/10^8, 223243127/10^8⟩
theorem cell3438_ok : cell3438.linearCheck = true ∨ cell3438.check = true :=
  Or.inl (by decide +kernel)

def cell3439 : QuadraticCell :=
  ⟨96, ![3, 20, 35, 35, 54], ![21, 123, 213, 213, 327], 3272493/10^8, 224929597/10^8⟩
theorem cell3439_ok : cell3439.linearCheck = true ∨ cell3439.check = true :=
  Or.inl (by decide +kernel)

def cell3440 : QuadraticCell :=
  ⟨96, ![3, 20, 35, 35, 55], ![21, 123, 213, 213, 333], 3272493/10^8, 218981413/10^8⟩
theorem cell3440_ok : cell3440.linearCheck = true ∨ cell3440.check = true :=
  Or.inl (by decide +kernel)

def cell3441 : QuadraticCell :=
  ⟨96, ![3, 20, 62, 64, 84], ![21, 123, 375, 387, 507], 3272493/10^8, 221567186/10^8⟩
theorem cell3441_ok : cell3441.linearCheck = true ∨ cell3441.check = true :=
  Or.inl (by decide +kernel)

def cell3442 : QuadraticCell :=
  ⟨96, ![3, 20, 62, 64, 85], ![21, 123, 375, 387, 513], 3272493/10^8, 222701504/10^8⟩
theorem cell3442_ok : cell3442.linearCheck = true ∨ cell3442.check = true :=
  Or.inl (by decide +kernel)

def cell3443 : QuadraticCell :=
  ⟨96, ![3, 20, 62, 65, 84], ![21, 123, 375, 393, 507], 3272493/10^8, 228077898/10^8⟩
theorem cell3443_ok : cell3443.linearCheck = true ∨ cell3443.check = true :=
  Or.inl (by decide +kernel)

def cell3444 : QuadraticCell :=
  ⟨96, ![3, 20, 62, 65, 85], ![21, 123, 375, 393, 513], 3272493/10^8, 229228348/10^8⟩
theorem cell3444_ok : cell3444.linearCheck = true ∨ cell3444.check = true :=
  Or.inr (by decide +kernel)

def cell3445 : QuadraticCell :=
  ⟨96, ![3, 20, 63, 64, 84], ![21, 123, 381, 387, 507], 3272493/10^8, 228108368/10^8⟩
theorem cell3445_ok : cell3445.linearCheck = true ∨ cell3445.check = true :=
  Or.inl (by decide +kernel)

def cell3446 : QuadraticCell :=
  ⟨96, ![3, 20, 63, 64, 85], ![21, 123, 381, 387, 513], 3272493/10^8, 229234701/10^8⟩
theorem cell3446_ok : cell3446.linearCheck = true ∨ cell3446.check = true :=
  Or.inr (by decide +kernel)

def cell3447 : QuadraticCell :=
  ⟨96, ![3, 20, 65, 67, 86], ![21, 123, 393, 405, 519], 3272493/10^8, 262691009/10^8⟩
theorem cell3447_ok : cell3447.linearCheck = true ∨ cell3447.check = true :=
  Or.inl (by decide +kernel)

def cell3448 : QuadraticCell :=
  ⟨96, ![3, 20, 65, 67, 87], ![21, 123, 393, 405, 525], 3272493/10^8, 263382011/10^8⟩
theorem cell3448_ok : cell3448.linearCheck = true ∨ cell3448.check = true :=
  Or.inl (by decide +kernel)

def cell3449 : QuadraticCell :=
  ⟨96, ![3, 20, 66, 66, 86], ![21, 123, 399, 399, 519], 3272493/10^8, 262749265/10^8⟩
theorem cell3449_ok : cell3449.linearCheck = true ∨ cell3449.check = true :=
  Or.inl (by decide +kernel)

def cell3450 : QuadraticCell :=
  ⟨96, ![3, 20, 66, 66, 87], ![21, 123, 399, 399, 525], 3272493/10^8, 263429755/10^8⟩
theorem cell3450_ok : cell3450.linearCheck = true ∨ cell3450.check = true :=
  Or.inl (by decide +kernel)

def cell3451 : QuadraticCell :=
  ⟨96, ![3, 20, 66, 67, 86], ![21, 123, 399, 405, 519], 3272493/10^8, 269201029/10^8⟩
theorem cell3451_ok : cell3451.linearCheck = true ∨ cell3451.check = true :=
  Or.inl (by decide +kernel)

def cell3452 : QuadraticCell :=
  ⟨96, ![3, 20, 66, 67, 87], ![21, 123, 399, 405, 525], 3272493/10^8, 269906316/10^8⟩
theorem cell3452_ok : cell3452.linearCheck = true ∨ cell3452.check = true :=
  Or.inl (by decide +kernel)

def cell3453 : QuadraticCell :=
  ⟨96, ![3, 20, 67, 67, 86], ![21, 123, 405, 405, 519], 3272493/10^8, 275657132/10^8⟩
theorem cell3453_ok : cell3453.linearCheck = true ∨ cell3453.check = true :=
  Or.inl (by decide +kernel)

def cell3454 : QuadraticCell :=
  ⟨96, ![3, 20, 67, 67, 87], ![21, 123, 405, 405, 525], 3272493/10^8, 276386046/10^8⟩
theorem cell3454_ok : cell3454.linearCheck = true ∨ cell3454.check = true :=
  Or.inl (by decide +kernel)

def cell3455 : QuadraticCell :=
  ⟨96, ![3, 21, 30, 32, 52], ![21, 129, 183, 195, 315], 3272493/10^8, 269412797/10^8⟩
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
end Profiles96_3072_3456
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles96_3072_3456.all_physical
