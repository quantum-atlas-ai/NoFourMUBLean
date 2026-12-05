module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles96_4224_4608

def cell4224 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 73, 73], ![63, 69, 183, 441, 441], 3272493/10^8, 229860637/10^8⟩
theorem cell4224_ok : cell4224.linearCheck = true ∨ cell4224.check = true :=
  Or.inr (by decide +kernel)

def cell4225 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 74, 77], ![63, 69, 183, 447, 465], 3272493/10^8, 262325669/10^8⟩
theorem cell4225_ok : cell4225.linearCheck = true ∨ cell4225.check = true :=
  Or.inl (by decide +kernel)

def cell4226 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 74, 78], ![63, 69, 183, 447, 471], 3272493/10^8, 268628319/10^8⟩
theorem cell4226_ok : cell4226.linearCheck = true ∨ cell4226.check = true :=
  Or.inl (by decide +kernel)

def cell4227 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 74, 79], ![63, 69, 183, 447, 477], 3272493/10^8, 274817864/10^8⟩
theorem cell4227_ok : cell4227.linearCheck = true ∨ cell4227.check = true :=
  Or.inl (by decide +kernel)

def cell4228 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 75, 76], ![63, 69, 183, 453, 459], 3272493/10^8, 262450522/10^8⟩
theorem cell4228_ok : cell4228.linearCheck = true ∨ cell4228.check = true :=
  Or.inl (by decide +kernel)

def cell4229 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 75, 77], ![63, 69, 183, 453, 465], 3272493/10^8, 268849411/10^8⟩
theorem cell4229_ok : cell4229.linearCheck = true ∨ cell4229.check = true :=
  Or.inl (by decide +kernel)

def cell4230 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 75, 78], ![63, 69, 183, 453, 471], 3272493/10^8, 275155266/10^8⟩
theorem cell4230_ok : cell4230.linearCheck = true ∨ cell4230.check = true :=
  Or.inl (by decide +kernel)

def cell4231 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 75, 79], ![63, 69, 183, 453, 477], 3272493/10^8, 281348236/10^8⟩
theorem cell4231_ok : cell4231.linearCheck = true ∨ cell4231.check = true :=
  Or.inl (by decide +kernel)

def cell4232 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 76, 76], ![63, 69, 183, 459, 459], 3272493/10^8, 268924537/10^8⟩
theorem cell4232_ok : cell4232.linearCheck = true ∨ cell4232.check = true :=
  Or.inl (by decide +kernel)

def cell4233 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 76, 77], ![63, 69, 183, 459, 465], 3272493/10^8, 275328160/10^8⟩
theorem cell4233_ok : cell4233.linearCheck = true ∨ cell4233.check = true :=
  Or.inl (by decide +kernel)

def cell4234 : QuadraticCell :=
  ⟨96, ![10, 11, 30, 77, 77], ![63, 69, 183, 465, 465], 3272493/10^8, 281738226/10^8⟩
theorem cell4234_ok : cell4234.linearCheck = true ∨ cell4234.check = true :=
  Or.inl (by decide +kernel)

def cell4235 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 72, 72], ![63, 69, 189, 435, 435], 3272493/10^8, 210652522/10^8⟩
theorem cell4235_ok : cell4235.linearCheck = true ∨ cell4235.check = true :=
  Or.inl (by decide +kernel)

def cell4236 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 72, 73], ![63, 69, 189, 435, 441], 3272493/10^8, 217193463/10^8⟩
theorem cell4236_ok : cell4236.linearCheck = true ∨ cell4236.check = true :=
  Or.inl (by decide +kernel)

def cell4237 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 72, 74], ![63, 69, 189, 435, 447], 3272493/10^8, 223733105/10^8⟩
theorem cell4237_ok : cell4237.linearCheck = true ∨ cell4237.check = true :=
  Or.inl (by decide +kernel)

def cell4238 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 72, 75], ![63, 69, 189, 435, 453], 3272493/10^8, 230244747/10^8⟩
theorem cell4238_ok : cell4238.linearCheck = true ∨ cell4238.check = true :=
  Or.inr (by decide +kernel)

def cell4239 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 73, 73], ![63, 69, 189, 441, 441], 3272493/10^8, 223734573/10^8⟩
theorem cell4239_ok : cell4239.linearCheck = true ∨ cell4239.check = true :=
  Or.inl (by decide +kernel)

def cell4240 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 73, 74], ![63, 69, 189, 441, 447], 3272493/10^8, 230274012/10^8⟩
theorem cell4240_ok : cell4240.linearCheck = true ∨ cell4240.check = true :=
  Or.inr (by decide +kernel)

def cell4241 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 74, 78], ![63, 69, 189, 447, 471], 3272493/10^8, 262455962/10^8⟩
theorem cell4241_ok : cell4241.linearCheck = true ∨ cell4241.check = true :=
  Or.inl (by decide +kernel)

def cell4242 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 74, 79], ![63, 69, 189, 447, 477], 3272493/10^8, 268628319/10^8⟩
theorem cell4242_ok : cell4242.linearCheck = true ∨ cell4242.check = true :=
  Or.inl (by decide +kernel)

def cell4243 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 75, 77], ![63, 69, 189, 453, 465], 3272493/10^8, 262687455/10^8⟩
theorem cell4243_ok : cell4243.linearCheck = true ∨ cell4243.check = true :=
  Or.inl (by decide +kernel)

def cell4244 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 75, 78], ![63, 69, 189, 453, 471], 3272493/10^8, 268978909/10^8⟩
theorem cell4244_ok : cell4244.linearCheck = true ∨ cell4244.check = true :=
  Or.inl (by decide +kernel)

def cell4245 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 75, 79], ![63, 69, 189, 453, 477], 3272493/10^8, 275155266/10^8⟩
theorem cell4245_ok : cell4245.linearCheck = true ∨ cell4245.check = true :=
  Or.inl (by decide +kernel)

def cell4246 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 76, 76], ![63, 69, 189, 459, 459], 3272493/10^8, 262766079/10^8⟩
theorem cell4246_ok : cell4246.linearCheck = true ∨ cell4246.check = true :=
  Or.inl (by decide +kernel)

def cell4247 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 76, 77], ![63, 69, 189, 459, 465], 3272493/10^8, 269158487/10^8⟩
theorem cell4247_ok : cell4247.linearCheck = true ∨ cell4247.check = true :=
  Or.inl (by decide +kernel)

def cell4248 : QuadraticCell :=
  ⟨96, ![10, 11, 31, 77, 77], ![63, 69, 189, 465, 465], 3272493/10^8, 275558003/10^8⟩
theorem cell4248_ok : cell4248.linearCheck = true ∨ cell4248.check = true :=
  Or.inl (by decide +kernel)

def cell4249 : QuadraticCell :=
  ⟨96, ![10, 11, 32, 74, 74], ![63, 69, 195, 447, 447], 3272493/10^8, 230875443/10^8⟩
theorem cell4249_ok : cell4249.linearCheck = true ∨ cell4249.check = true :=
  Or.inr (by decide +kernel)

def cell4250 : QuadraticCell :=
  ⟨96, ![10, 11, 32, 74, 79], ![63, 69, 195, 447, 477], 3272493/10^8, 262613267/10^8⟩
theorem cell4250_ok : cell4250.linearCheck = true ∨ cell4250.check = true :=
  Or.inl (by decide +kernel)

def cell4251 : QuadraticCell :=
  ⟨96, ![10, 11, 32, 75, 78], ![63, 69, 195, 453, 471], 3272493/10^8, 262980170/10^8⟩
theorem cell4251_ok : cell4251.linearCheck = true ∨ cell4251.check = true :=
  Or.inl (by decide +kernel)

def cell4252 : QuadraticCell :=
  ⟨96, ![10, 11, 32, 75, 79], ![63, 69, 195, 453, 477], 3272493/10^8, 269135424/10^8⟩
theorem cell4252_ok : cell4252.linearCheck = true ∨ cell4252.check = true :=
  Or.inl (by decide +kernel)

def cell4253 : QuadraticCell :=
  ⟨96, ![10, 11, 32, 76, 77], ![63, 69, 195, 459, 465], 3272493/10^8, 263167994/10^8⟩
theorem cell4253_ok : cell4253.linearCheck = true ∨ cell4253.check = true :=
  Or.inl (by decide +kernel)

def cell4254 : QuadraticCell :=
  ⟨96, ![10, 11, 32, 77, 77], ![63, 69, 195, 465, 465], 3272493/10^8, 269553923/10^8⟩
theorem cell4254_ok : cell4254.linearCheck = true ∨ cell4254.check = true :=
  Or.inl (by decide +kernel)

def cell4255 : QuadraticCell :=
  ⟨96, ![10, 11, 33, 74, 74], ![63, 69, 201, 447, 447], 3272493/10^8, 225170604/10^8⟩
theorem cell4255_ok : cell4255.linearCheck = true ∨ cell4255.check = true :=
  Or.inl (by decide +kernel)

def cell4256 : QuadraticCell :=
  ⟨96, ![10, 11, 33, 75, 79], ![63, 69, 201, 453, 477], 3272493/10^8, 263327227/10^8⟩
theorem cell4256_ok : cell4256.linearCheck = true ∨ cell4256.check = true :=
  Or.inl (by decide +kernel)

def cell4257 : QuadraticCell :=
  ⟨96, ![10, 11, 33, 77, 77], ![63, 69, 201, 465, 465], 3272493/10^8, 263764581/10^8⟩
theorem cell4257_ok : cell4257.linearCheck = true ∨ cell4257.check = true :=
  Or.inl (by decide +kernel)

def cell4258 : QuadraticCell :=
  ⟨96, ![10, 11, 34, 74, 74], ![63, 69, 207, 447, 447], 3272493/10^8, 219742711/10^8⟩
theorem cell4258_ok : cell4258.linearCheck = true ∨ cell4258.check = true :=
  Or.inl (by decide +kernel)

def cell4259 : QuadraticCell :=
  ⟨96, ![10, 11, 34, 74, 75], ![63, 69, 207, 447, 453], 3272493/10^8, 226221877/10^8⟩
theorem cell4259_ok : cell4259.linearCheck = true ∨ cell4259.check = true :=
  Or.inl (by decide +kernel)

def cell4260 : QuadraticCell :=
  ⟨96, ![10, 11, 35, 74, 74], ![63, 69, 213, 447, 447], 3272493/10^8, 214636868/10^8⟩
theorem cell4260_ok : cell4260.linearCheck = true ∨ cell4260.check = true :=
  Or.inl (by decide +kernel)

def cell4261 : QuadraticCell :=
  ⟨96, ![10, 11, 35, 74, 75], ![63, 69, 213, 447, 453], 3272493/10^8, 221097930/10^8⟩
theorem cell4261_ok : cell4261.linearCheck = true ∨ cell4261.check = true :=
  Or.inl (by decide +kernel)

def cell4262 : QuadraticCell :=
  ⟨96, ![10, 11, 35, 75, 75], ![63, 69, 213, 453, 453], 3272493/10^8, 227563720/10^8⟩
theorem cell4262_ok : cell4262.linearCheck = true ∨ cell4262.check = true :=
  Or.inl (by decide +kernel)

def cell4263 : QuadraticCell :=
  ⟨96, ![10, 12, 28, 74, 76], ![63, 75, 171, 447, 459], 3272493/10^8, 264657577/10^8⟩
theorem cell4263_ok : cell4263.linearCheck = true ∨ cell4263.check = true :=
  Or.inl (by decide +kernel)

def cell4264 : QuadraticCell :=
  ⟨96, ![10, 12, 28, 74, 77], ![63, 75, 171, 447, 465], 3272493/10^8, 271093482/10^8⟩
theorem cell4264_ok : cell4264.linearCheck = true ∨ cell4264.check = true :=
  Or.inl (by decide +kernel)

def cell4265 : QuadraticCell :=
  ⟨96, ![10, 12, 28, 75, 75], ![63, 75, 171, 453, 453], 3272493/10^8, 264694661/10^8⟩
theorem cell4265_ok : cell4265.linearCheck = true ∨ cell4265.check = true :=
  Or.inl (by decide +kernel)

def cell4266 : QuadraticCell :=
  ⟨96, ![10, 12, 28, 75, 76], ![63, 75, 171, 453, 459], 3272493/10^8, 271192365/10^8⟩
theorem cell4266_ok : cell4266.linearCheck = true ∨ cell4266.check = true :=
  Or.inl (by decide +kernel)

def cell4267 : QuadraticCell :=
  ⟨96, ![10, 12, 28, 75, 77], ![63, 75, 171, 453, 465], 3272493/10^8, 277629703/10^8⟩
theorem cell4267_ok : cell4267.linearCheck = true ∨ cell4267.check = true :=
  Or.inl (by decide +kernel)

def cell4268 : QuadraticCell :=
  ⟨96, ![10, 12, 29, 74, 77], ![63, 75, 177, 447, 465], 3272493/10^8, 264657577/10^8⟩
theorem cell4268_ok : cell4268.linearCheck = true ∨ cell4268.check = true :=
  Or.inl (by decide +kernel)

def cell4269 : QuadraticCell :=
  ⟨96, ![10, 12, 29, 75, 76], ![63, 75, 177, 453, 459], 3272493/10^8, 264760248/10^8⟩
theorem cell4269_ok : cell4269.linearCheck = true ∨ cell4269.check = true :=
  Or.inl (by decide +kernel)

def cell4270 : QuadraticCell :=
  ⟨96, ![10, 12, 29, 75, 77], ![63, 75, 177, 453, 465], 3272493/10^8, 271192365/10^8⟩
theorem cell4270_ok : cell4270.linearCheck = true ∨ cell4270.check = true :=
  Or.inl (by decide +kernel)

def cell4271 : QuadraticCell :=
  ⟨96, ![10, 12, 30, 72, 74], ![63, 75, 183, 435, 447], 3272493/10^8, 225808214/10^8⟩
theorem cell4271_ok : cell4271.linearCheck = true ∨ cell4271.check = true :=
  Or.inl (by decide +kernel)

def cell4272 : QuadraticCell :=
  ⟨96, ![10, 12, 30, 75, 77], ![63, 75, 183, 453, 465], 3272493/10^8, 264854033/10^8⟩
theorem cell4272_ok : cell4272.linearCheck = true ∨ cell4272.check = true :=
  Or.inl (by decide +kernel)

def cell4273 : QuadraticCell :=
  ⟨96, ![10, 12, 30, 76, 76], ![63, 75, 183, 459, 459], 3272493/10^8, 264920963/10^8⟩
theorem cell4273_ok : cell4273.linearCheck = true ∨ cell4273.check = true :=
  Or.inl (by decide +kernel)

def cell4274 : QuadraticCell :=
  ⟨96, ![10, 12, 30, 76, 77], ![63, 75, 183, 459, 465], 3272493/10^8, 271349271/10^8⟩
theorem cell4274_ok : cell4274.linearCheck = true ∨ cell4274.check = true :=
  Or.inl (by decide +kernel)

def cell4275 : QuadraticCell :=
  ⟨96, ![10, 12, 30, 77, 77], ![63, 75, 183, 465, 465], 3272493/10^8, 277782973/10^8⟩
theorem cell4275_ok : cell4275.linearCheck = true ∨ cell4275.check = true :=
  Or.inl (by decide +kernel)

def cell4276 : QuadraticCell :=
  ⟨96, ![10, 12, 31, 72, 74], ![63, 75, 189, 435, 447], 3272493/10^8, 219627300/10^8⟩
theorem cell4276_ok : cell4276.linearCheck = true ∨ cell4276.check = true :=
  Or.inl (by decide +kernel)

def cell4277 : QuadraticCell :=
  ⟨96, ![10, 12, 31, 72, 75], ![63, 75, 189, 435, 453], 3272493/10^8, 226151965/10^8⟩
theorem cell4277_ok : cell4277.linearCheck = true ∨ cell4277.check = true :=
  Or.inl (by decide +kernel)

def cell4278 : QuadraticCell :=
  ⟨96, ![10, 12, 31, 73, 74], ![63, 75, 189, 441, 447], 3272493/10^8, 226162112/10^8⟩
theorem cell4278_ok : cell4278.linearCheck = true ∨ cell4278.check = true :=
  Or.inl (by decide +kernel)

def cell4279 : QuadraticCell :=
  ⟨96, ![10, 12, 31, 76, 77], ![63, 75, 189, 459, 465], 3272493/10^8, 265138929/10^8⟩
theorem cell4279_ok : cell4279.linearCheck = true ∨ cell4279.check = true :=
  Or.inl (by decide +kernel)

def cell4280 : QuadraticCell :=
  ⟨96, ![10, 12, 31, 77, 77], ![63, 75, 189, 465, 465], 3272493/10^8, 271563426/10^8⟩
theorem cell4280_ok : cell4280.linearCheck = true ∨ cell4280.check = true :=
  Or.inl (by decide +kernel)

def cell4281 : QuadraticCell :=
  ⟨96, ![10, 12, 32, 74, 74], ![63, 75, 195, 447, 447], 3272493/10^8, 226708359/10^8⟩
theorem cell4281_ok : cell4281.linearCheck = true ∨ cell4281.check = true :=
  Or.inl (by decide +kernel)

def cell4282 : QuadraticCell :=
  ⟨96, ![10, 12, 32, 77, 77], ![63, 75, 195, 465, 465], 3272493/10^8, 265510762/10^8⟩
theorem cell4282_ok : cell4282.linearCheck = true ∨ cell4282.check = true :=
  Or.inl (by decide +kernel)

def cell4283 : QuadraticCell :=
  ⟨96, ![10, 12, 33, 74, 74], ![63, 75, 201, 447, 447], 3272493/10^8, 220933744/10^8⟩
theorem cell4283_ok : cell4283.linearCheck = true ∨ cell4283.check = true :=
  Or.inl (by decide +kernel)

def cell4284 : QuadraticCell :=
  ⟨96, ![10, 12, 33, 74, 75], ![63, 75, 201, 447, 453], 3272493/10^8, 227443240/10^8⟩
theorem cell4284_ok : cell4284.linearCheck = true ∨ cell4284.check = true :=
  Or.inl (by decide +kernel)

def cell4285 : QuadraticCell :=
  ⟨96, ![10, 12, 33, 77, 77], ![63, 75, 201, 465, 465], 3272493/10^8, 259663455/10^8⟩
theorem cell4285_ok : cell4285.linearCheck = true ∨ cell4285.check = true :=
  Or.inr (by decide +kernel)

def cell4286 : QuadraticCell :=
  ⟨96, ![10, 12, 34, 74, 76], ![63, 75, 207, 447, 459], 3272493/10^8, 228361807/10^8⟩
theorem cell4286_ok : cell4286.linearCheck = true ∨ cell4286.check = true :=
  Or.inl (by decide +kernel)

def cell4287 : QuadraticCell :=
  ⟨96, ![10, 12, 35, 74, 76], ![63, 75, 213, 447, 459], 3272493/10^8, 223127457/10^8⟩
theorem cell4287_ok : cell4287.linearCheck = true ∨ cell4287.check = true :=
  Or.inl (by decide +kernel)

def cell4288 : QuadraticCell :=
  ⟨96, ![10, 12, 35, 74, 77], ![63, 75, 213, 447, 465], 3272493/10^8, 229457943/10^8⟩
theorem cell4288_ok : cell4288.linearCheck = true ∨ cell4288.check = true :=
  Or.inr (by decide +kernel)

def cell4289 : QuadraticCell :=
  ⟨96, ![10, 12, 35, 75, 76], ![63, 75, 213, 453, 459], 3272493/10^8, 229618583/10^8⟩
theorem cell4289_ok : cell4289.linearCheck = true ∨ cell4289.check = true :=
  Or.inr (by decide +kernel)

def cell4290 : QuadraticCell :=
  ⟨96, ![10, 12, 36, 74, 76], ![63, 75, 219, 447, 459], 3272493/10^8, 218241094/10^8⟩
theorem cell4290_ok : cell4290.linearCheck = true ∨ cell4290.check = true :=
  Or.inl (by decide +kernel)

def cell4291 : QuadraticCell :=
  ⟨96, ![10, 12, 36, 74, 77], ![63, 75, 219, 447, 465], 3272493/10^8, 224538304/10^8⟩
theorem cell4291_ok : cell4291.linearCheck = true ∨ cell4291.check = true :=
  Or.inl (by decide +kernel)

def cell4292 : QuadraticCell :=
  ⟨96, ![10, 12, 36, 75, 76], ![63, 75, 219, 453, 459], 3272493/10^8, 224714924/10^8⟩
theorem cell4292_ok : cell4292.linearCheck = true ∨ cell4292.check = true :=
  Or.inl (by decide +kernel)

def cell4293 : QuadraticCell :=
  ⟨96, ![10, 12, 36, 75, 77], ![63, 75, 219, 453, 465], 3272493/10^8, 231019440/10^8⟩
theorem cell4293_ok : cell4293.linearCheck = true ∨ cell4293.check = true :=
  Or.inr (by decide +kernel)

def cell4294 : QuadraticCell :=
  ⟨96, ![10, 12, 37, 74, 76], ![63, 75, 225, 447, 459], 3272493/10^8, 213748191/10^8⟩
theorem cell4294_ok : cell4294.linearCheck = true ∨ cell4294.check = true :=
  Or.inl (by decide +kernel)

def cell4295 : QuadraticCell :=
  ⟨96, ![10, 12, 37, 74, 77], ![63, 75, 225, 447, 465], 3272493/10^8, 220005442/10^8⟩
theorem cell4295_ok : cell4295.linearCheck = true ∨ cell4295.check = true :=
  Or.inl (by decide +kernel)

def cell4296 : QuadraticCell :=
  ⟨96, ![10, 12, 37, 75, 76], ![63, 75, 225, 453, 459], 3272493/10^8, 220199831/10^8⟩
theorem cell4296_ok : cell4296.linearCheck = true ∨ cell4296.check = true :=
  Or.inl (by decide +kernel)

def cell4297 : QuadraticCell :=
  ⟨96, ![10, 12, 37, 75, 77], ![63, 75, 225, 453, 465], 3272493/10^8, 226466292/10^8⟩
theorem cell4297_ok : cell4297.linearCheck = true ∨ cell4297.check = true :=
  Or.inl (by decide +kernel)

def cell4298 : QuadraticCell :=
  ⟨96, ![10, 13, 28, 74, 76], ![63, 81, 171, 447, 459], 3272493/10^8, 260451096/10^8⟩
theorem cell4298_ok : cell4298.linearCheck = true ∨ cell4298.check = true :=
  Or.inr (by decide +kernel)

def cell4299 : QuadraticCell :=
  ⟨96, ![10, 13, 28, 74, 77], ![63, 81, 171, 447, 465], 3272493/10^8, 266908214/10^8⟩
theorem cell4299_ok : cell4299.linearCheck = true ∨ cell4299.check = true :=
  Or.inl (by decide +kernel)

def cell4300 : QuadraticCell :=
  ⟨96, ![10, 13, 28, 75, 75], ![63, 81, 171, 453, 453], 3272493/10^8, 260480034/10^8⟩
theorem cell4300_ok : cell4300.linearCheck = true ∨ cell4300.check = true :=
  Or.inr (by decide +kernel)

def cell4301 : QuadraticCell :=
  ⟨96, ![10, 13, 28, 75, 76], ![63, 81, 171, 453, 459], 3272493/10^8, 266991204/10^8⟩
theorem cell4301_ok : cell4301.linearCheck = true ∨ cell4301.check = true :=
  Or.inl (by decide +kernel)

def cell4302 : QuadraticCell :=
  ⟨96, ![10, 13, 28, 75, 77], ![63, 81, 171, 453, 465], 3272493/10^8, 273449144/10^8⟩
theorem cell4302_ok : cell4302.linearCheck = true ∨ cell4302.check = true :=
  Or.inl (by decide +kernel)

def cell4303 : QuadraticCell :=
  ⟨96, ![10, 13, 29, 74, 77], ![63, 81, 177, 447, 465], 3272493/10^8, 260451096/10^8⟩
theorem cell4303_ok : cell4303.linearCheck = true ∨ cell4303.check = true :=
  Or.inr (by decide +kernel)

def cell4304 : QuadraticCell :=
  ⟨96, ![10, 13, 29, 75, 76], ![63, 81, 177, 453, 459], 3272493/10^8, 260537549/10^8⟩
theorem cell4304_ok : cell4304.linearCheck = true ∨ cell4304.check = true :=
  Or.inr (by decide +kernel)

def cell4305 : QuadraticCell :=
  ⟨96, ![10, 13, 29, 75, 77], ![63, 81, 177, 453, 465], 3272493/10^8, 266991204/10^8⟩
theorem cell4305_ok : cell4305.linearCheck = true ∨ cell4305.check = true :=
  Or.inl (by decide +kernel)

def cell4306 : QuadraticCell :=
  ⟨96, ![10, 13, 30, 72, 74], ![63, 81, 183, 435, 447], 3272493/10^8, 221535402/10^8⟩
theorem cell4306_ok : cell4306.linearCheck = true ∨ cell4306.check = true :=
  Or.inl (by decide +kernel)

def cell4307 : QuadraticCell :=
  ⟨96, ![10, 13, 30, 72, 75], ![63, 81, 183, 435, 453], 3272493/10^8, 228072539/10^8⟩
theorem cell4307_ok : cell4307.linearCheck = true ∨ cell4307.check = true :=
  Or.inl (by decide +kernel)

def cell4308 : QuadraticCell :=
  ⟨96, ![10, 13, 30, 73, 74], ![63, 81, 183, 441, 447], 3272493/10^8, 228056241/10^8⟩
theorem cell4308_ok : cell4308.linearCheck = true ∨ cell4308.check = true :=
  Or.inl (by decide +kernel)

def cell4309 : QuadraticCell :=
  ⟨96, ![10, 13, 30, 75, 77], ![63, 81, 183, 453, 465], 3272493/10^8, 260623372/10^8⟩
theorem cell4309_ok : cell4309.linearCheck = true ∨ cell4309.check = true :=
  Or.inr (by decide +kernel)

def cell4310 : QuadraticCell :=
  ⟨96, ![10, 13, 30, 76, 76], ![63, 81, 183, 459, 459], 3272493/10^8, 260682260/10^8⟩
theorem cell4310_ok : cell4310.linearCheck = true ∨ cell4310.check = true :=
  Or.inr (by decide +kernel)

def cell4311 : QuadraticCell :=
  ⟨96, ![10, 13, 30, 76, 77], ![63, 81, 183, 459, 465], 3272493/10^8, 267132419/10^8⟩
theorem cell4311_ok : cell4311.linearCheck = true ∨ cell4311.check = true :=
  Or.inl (by decide +kernel)

def cell4312 : QuadraticCell :=
  ⟨96, ![10, 13, 30, 77, 77], ![63, 81, 183, 465, 465], 3272493/10^8, 273587026/10^8⟩
theorem cell4312_ok : cell4312.linearCheck = true ∨ cell4312.check = true :=
  Or.inl (by decide +kernel)

def cell4313 : QuadraticCell :=
  ⟨96, ![10, 13, 31, 72, 74], ![63, 81, 189, 435, 447], 3272493/10^8, 215307942/10^8⟩
theorem cell4313_ok : cell4313.linearCheck = true ∨ cell4313.check = true :=
  Or.inl (by decide +kernel)

def cell4314 : QuadraticCell :=
  ⟨96, ![10, 13, 31, 72, 75], ![63, 81, 189, 435, 453], 3272493/10^8, 221842138/10^8⟩
theorem cell4314_ok : cell4314.linearCheck = true ∨ cell4314.check = true :=
  Or.inl (by decide +kernel)

def cell4315 : QuadraticCell :=
  ⟨96, ![10, 13, 31, 73, 74], ![63, 81, 189, 441, 447], 3272493/10^8, 221833499/10^8⟩
theorem cell4315_ok : cell4315.linearCheck = true ∨ cell4315.check = true :=
  Or.inl (by decide +kernel)

def cell4316 : QuadraticCell :=
  ⟨96, ![10, 13, 31, 73, 75], ![63, 81, 189, 441, 453], 3272493/10^8, 228366888/10^8⟩
theorem cell4316_ok : cell4316.linearCheck = true ∨ cell4316.check = true :=
  Or.inl (by decide +kernel)

def cell4317 : QuadraticCell :=
  ⟨96, ![10, 13, 31, 74, 74], ![63, 81, 189, 447, 447], 3272493/10^8, 228377103/10^8⟩
theorem cell4317_ok : cell4317.linearCheck = true ∨ cell4317.check = true :=
  Or.inl (by decide +kernel)

def cell4318 : QuadraticCell :=
  ⟨96, ![10, 13, 31, 76, 77], ![63, 81, 189, 459, 465], 3272493/10^8, 260884511/10^8⟩
theorem cell4318_ok : cell4318.linearCheck = true ∨ cell4318.check = true :=
  Or.inr (by decide +kernel)

def cell4319 : QuadraticCell :=
  ⟨96, ![10, 13, 31, 77, 77], ![63, 81, 189, 465, 465], 3272493/10^8, 267331160/10^8⟩
theorem cell4319_ok : cell4319.linearCheck = true ∨ cell4319.check = true :=
  Or.inl (by decide +kernel)

def cell4320 : QuadraticCell :=
  ⟨96, ![10, 13, 32, 74, 74], ![63, 81, 195, 447, 447], 3272493/10^8, 222325305/10^8⟩
theorem cell4320_ok : cell4320.linearCheck = true ∨ cell4320.check = true :=
  Or.inl (by decide +kernel)

def cell4321 : QuadraticCell :=
  ⟨96, ![10, 13, 32, 74, 75], ![63, 81, 195, 447, 453], 3272493/10^8, 228854184/10^8⟩
theorem cell4321_ok : cell4321.linearCheck = true ∨ cell4321.check = true :=
  Or.inr (by decide +kernel)

def cell4322 : QuadraticCell :=
  ⟨96, ![10, 13, 32, 77, 77], ![63, 81, 195, 465, 465], 3272493/10^8, 261233131/10^8⟩
theorem cell4322_ok : cell4322.linearCheck = true ∨ cell4322.check = true :=
  Or.inr (by decide +kernel)

def cell4323 : QuadraticCell :=
  ⟨96, ![10, 13, 33, 74, 74], ![63, 81, 201, 447, 447], 3272493/10^8, 216484979/10^8⟩
theorem cell4323_ok : cell4323.linearCheck = true ∨ cell4323.check = true :=
  Or.inl (by decide +kernel)

def cell4324 : QuadraticCell :=
  ⟨96, ![10, 13, 33, 74, 75], ![63, 81, 201, 447, 453], 3272493/10^8, 223007440/10^8⟩
theorem cell4324_ok : cell4324.linearCheck = true ∨ cell4324.check = true :=
  Or.inl (by decide +kernel)

def cell4325 : QuadraticCell :=
  ⟨96, ![10, 13, 33, 74, 76], ![63, 81, 201, 447, 459], 3272493/10^8, 229484472/10^8⟩
theorem cell4325_ok : cell4325.linearCheck = true ∨ cell4325.check = true :=
  Or.inr (by decide +kernel)

def cell4326 : QuadraticCell :=
  ⟨96, ![10, 13, 33, 75, 75], ![63, 81, 201, 453, 453], 3272493/10^8, 229531117/10^8⟩
theorem cell4326_ok : cell4326.linearCheck = true ∨ cell4326.check = true :=
  Or.inr (by decide +kernel)

def cell4327 : QuadraticCell :=
  ⟨96, ![10, 13, 34, 74, 76], ![63, 81, 207, 447, 459], 3272493/10^8, 223875262/10^8⟩
theorem cell4327_ok : cell4327.linearCheck = true ∨ cell4327.check = true :=
  Or.inl (by decide +kernel)

def cell4328 : QuadraticCell :=
  ⟨96, ![10, 13, 34, 74, 77], ![63, 81, 207, 447, 465], 3272493/10^8, 230264024/10^8⟩
theorem cell4328_ok : cell4328.linearCheck = true ∨ cell4328.check = true :=
  Or.inr (by decide +kernel)

def cell4329 : QuadraticCell :=
  ⟨96, ![10, 13, 34, 75, 76], ![63, 81, 207, 453, 459], 3272493/10^8, 230393136/10^8⟩
theorem cell4329_ok : cell4329.linearCheck = true ∨ cell4329.check = true :=
  Or.inr (by decide +kernel)

def cell4330 : QuadraticCell :=
  ⟨96, ![10, 13, 35, 74, 76], ![63, 81, 213, 447, 459], 3272493/10^8, 218559052/10^8⟩
theorem cell4330_ok : cell4330.linearCheck = true ∨ cell4330.check = true :=
  Or.inl (by decide +kernel)

def cell4331 : QuadraticCell :=
  ⟨96, ![10, 13, 35, 74, 77], ![63, 81, 213, 447, 465], 3272493/10^8, 224922927/10^8⟩
theorem cell4331_ok : cell4331.linearCheck = true ∨ cell4331.check = true :=
  Or.inl (by decide +kernel)

def cell4332 : QuadraticCell :=
  ⟨96, ![10, 13, 35, 75, 76], ![63, 81, 213, 453, 459], 3272493/10^8, 225066111/10^8⟩
theorem cell4332_ok : cell4332.linearCheck = true ∨ cell4332.check = true :=
  Or.inl (by decide +kernel)

def cell4333 : QuadraticCell :=
  ⟨96, ![10, 13, 36, 74, 76], ![63, 81, 219, 447, 459], 3272493/10^8, 213581304/10^8⟩
theorem cell4333_ok : cell4333.linearCheck = true ∨ cell4333.check = true :=
  Or.inl (by decide +kernel)

def cell4334 : QuadraticCell :=
  ⟨96, ![10, 13, 36, 74, 77], ![63, 81, 219, 447, 465], 3272493/10^8, 219914589/10^8⟩
theorem cell4334_ok : cell4334.linearCheck = true ∨ cell4334.check = true :=
  Or.inl (by decide +kernel)

def cell4335 : QuadraticCell :=
  ⟨96, ![10, 13, 36, 75, 76], ![63, 81, 219, 453, 459], 3272493/10^8, 220073758/10^8⟩
theorem cell4335_ok : cell4335.linearCheck = true ∨ cell4335.check = true :=
  Or.inl (by decide +kernel)

def cell4336 : QuadraticCell :=
  ⟨96, ![10, 13, 36, 75, 77], ![63, 81, 219, 453, 465], 3272493/10^8, 226412946/10^8⟩
theorem cell4336_ok : cell4336.linearCheck = true ∨ cell4336.check = true :=
  Or.inl (by decide +kernel)

def cell4337 : QuadraticCell :=
  ⟨96, ![10, 13, 37, 74, 76], ![63, 81, 225, 447, 459], 3272493/10^8, 208988246/10^8⟩
theorem cell4337_ok : cell4337.linearCheck = true ∨ cell4337.check = true :=
  Or.inl (by decide +kernel)

def cell4338 : QuadraticCell :=
  ⟨96, ![10, 13, 37, 74, 77], ![63, 81, 225, 447, 465], 3272493/10^8, 215284396/10^8⟩
theorem cell4338_ok : cell4338.linearCheck = true ∨ cell4338.check = true :=
  Or.inl (by decide +kernel)

def cell4339 : QuadraticCell :=
  ⟨96, ![10, 13, 37, 75, 76], ![63, 81, 225, 453, 459], 3272493/10^8, 215461429/10^8⟩
theorem cell4339_ok : cell4339.linearCheck = true ∨ cell4339.check = true :=
  Or.inl (by decide +kernel)

def cell4340 : QuadraticCell :=
  ⟨96, ![10, 13, 37, 75, 77], ![63, 81, 225, 453, 465], 3272493/10^8, 221765240/10^8⟩
theorem cell4340_ok : cell4340.linearCheck = true ∨ cell4340.check = true :=
  Or.inl (by decide +kernel)

def cell4341 : QuadraticCell :=
  ⟨96, ![10, 14, 30, 74, 74], ![63, 87, 183, 447, 447], 3272493/10^8, 230097880/10^8⟩
theorem cell4341_ok : cell4341.linearCheck = true ∨ cell4341.check = true :=
  Or.inr (by decide +kernel)

def cell4342 : QuadraticCell :=
  ⟨96, ![10, 14, 31, 74, 74], ![63, 87, 189, 447, 447], 3272493/10^8, 223835357/10^8⟩
theorem cell4342_ok : cell4342.linearCheck = true ∨ cell4342.check = true :=
  Or.inl (by decide +kernel)

def cell4343 : QuadraticCell :=
  ⟨96, ![10, 14, 31, 74, 75], ![63, 87, 189, 447, 453], 3272493/10^8, 230374897/10^8⟩
theorem cell4343_ok : cell4343.linearCheck = true ∨ cell4343.check = true :=
  Or.inr (by decide +kernel)

def cell4344 : QuadraticCell :=
  ⟨96, ![10, 14, 32, 74, 74], ![63, 87, 195, 447, 447], 3272493/10^8, 217732591/10^8⟩
theorem cell4344_ok : cell4344.linearCheck = true ∨ cell4344.check = true :=
  Or.inl (by decide +kernel)

def cell4345 : QuadraticCell :=
  ⟨96, ![10, 14, 32, 74, 75], ![63, 87, 195, 447, 453], 3272493/10^8, 224269278/10^8⟩
theorem cell4345_ok : cell4345.linearCheck = true ∨ cell4345.check = true :=
  Or.inl (by decide +kernel)

def cell4346 : QuadraticCell :=
  ⟨96, ![10, 14, 32, 75, 75], ![63, 87, 195, 453, 453], 3272493/10^8, 230806369/10^8⟩
theorem cell4346_ok : cell4346.linearCheck = true ∨ cell4346.check = true :=
  Or.inr (by decide +kernel)

def cell4347 : QuadraticCell :=
  ⟨96, ![10, 14, 33, 74, 74], ![63, 87, 201, 447, 447], 3272493/10^8, 211830629/10^8⟩
theorem cell4347_ok : cell4347.linearCheck = true ∨ cell4347.check = true :=
  Or.inl (by decide +kernel)

def cell4348 : QuadraticCell :=
  ⟨96, ![10, 14, 33, 74, 75], ![63, 87, 201, 447, 453], 3272493/10^8, 218362815/10^8⟩
theorem cell4348_ok : cell4348.linearCheck = true ∨ cell4348.check = true :=
  Or.inl (by decide +kernel)

def cell4349 : QuadraticCell :=
  ⟨96, ![10, 14, 33, 75, 75], ![63, 87, 201, 453, 453], 3272493/10^8, 224895678/10^8⟩
theorem cell4349_ok : cell4349.linearCheck = true ∨ cell4349.check = true :=
  Or.inl (by decide +kernel)

def cell4350 : QuadraticCell :=
  ⟨96, ![10, 15, 30, 74, 74], ![63, 93, 183, 447, 447], 3272493/10^8, 225386350/10^8⟩
theorem cell4350_ok : cell4350.linearCheck = true ∨ cell4350.check = true :=
  Or.inl (by decide +kernel)

def cell4351 : QuadraticCell :=
  ⟨96, ![10, 15, 31, 74, 74], ![63, 93, 189, 447, 447], 3272493/10^8, 219086881/10^8⟩
theorem cell4351_ok : cell4351.linearCheck = true ∨ cell4351.check = true :=
  Or.inl (by decide +kernel)

def cell4352 : QuadraticCell :=
  ⟨96, ![10, 15, 31, 74, 75], ![63, 93, 189, 447, 453], 3272493/10^8, 225629848/10^8⟩
theorem cell4352_ok : cell4352.linearCheck = true ∨ cell4352.check = true :=
  Or.inl (by decide +kernel)

def cell4353 : QuadraticCell :=
  ⟨96, ![10, 15, 32, 74, 74], ![63, 93, 195, 447, 447], 3272493/10^8, 212936973/10^8⟩
theorem cell4353_ok : cell4353.linearCheck = true ∨ cell4353.check = true :=
  Or.inl (by decide +kernel)

def cell4354 : QuadraticCell :=
  ⟨96, ![10, 15, 32, 74, 75], ![63, 93, 195, 447, 453], 3272493/10^8, 219478526/10^8⟩
theorem cell4354_ok : cell4354.linearCheck = true ∨ cell4354.check = true :=
  Or.inl (by decide +kernel)

def cell4355 : QuadraticCell :=
  ⟨96, ![10, 15, 32, 75, 75], ![63, 93, 195, 453, 453], 3272493/10^8, 226020210/10^8⟩
theorem cell4355_ok : cell4355.linearCheck = true ∨ cell4355.check = true :=
  Or.inl (by decide +kernel)

def cell4356 : QuadraticCell :=
  ⟨96, ![10, 15, 33, 74, 74], ![63, 93, 201, 447, 447], 3272493/10^8, 206977445/10^8⟩
theorem cell4356_ok : cell4356.linearCheck = true ∨ cell4356.check = true :=
  Or.inl (by decide +kernel)

def cell4357 : QuadraticCell :=
  ⟨96, ![10, 15, 33, 74, 75], ![63, 93, 201, 447, 453], 3272493/10^8, 213516294/10^8⟩
theorem cell4357_ok : cell4357.linearCheck = true ∨ cell4357.check = true :=
  Or.inl (by decide +kernel)

def cell4358 : QuadraticCell :=
  ⟨96, ![10, 15, 33, 75, 75], ![63, 93, 201, 453, 453], 3272493/10^8, 220055438/10^8⟩
theorem cell4358_ok : cell4358.linearCheck = true ∨ cell4358.check = true :=
  Or.inl (by decide +kernel)

def cell4359 : QuadraticCell :=
  ⟨96, ![11, 11, 26, 74, 74], ![69, 69, 159, 447, 447], 3272493/10^8, 265008798/10^8⟩
theorem cell4359_ok : cell4359.linearCheck = true ∨ cell4359.check = true :=
  Or.inl (by decide +kernel)

def cell4360 : QuadraticCell :=
  ⟨96, ![11, 11, 26, 74, 75], ![69, 69, 159, 447, 453], 3272493/10^8, 271543897/10^8⟩
theorem cell4360_ok : cell4360.linearCheck = true ∨ cell4360.check = true :=
  Or.inl (by decide +kernel)

def cell4361 : QuadraticCell :=
  ⟨96, ![11, 11, 26, 75, 75], ![69, 69, 159, 453, 453], 3272493/10^8, 278079406/10^8⟩
theorem cell4361_ok : cell4361.linearCheck = true ∨ cell4361.check = true :=
  Or.inl (by decide +kernel)

def cell4362 : QuadraticCell :=
  ⟨96, ![11, 11, 27, 74, 75], ![69, 69, 165, 447, 453], 3272493/10^8, 265008798/10^8⟩
theorem cell4362_ok : cell4362.linearCheck = true ∨ cell4362.check = true :=
  Or.inl (by decide +kernel)

def cell4363 : QuadraticCell :=
  ⟨96, ![11, 11, 27, 75, 75], ![69, 69, 165, 453, 453], 3272493/10^8, 271543897/10^8⟩
theorem cell4363_ok : cell4363.linearCheck = true ∨ cell4363.check = true :=
  Or.inl (by decide +kernel)

def cell4364 : QuadraticCell :=
  ⟨96, ![11, 11, 28, 72, 72], ![69, 69, 171, 435, 435], 3272493/10^8, 225841718/10^8⟩
theorem cell4364_ok : cell4364.linearCheck = true ∨ cell4364.check = true :=
  Or.inl (by decide +kernel)

def cell4365 : QuadraticCell :=
  ⟨96, ![11, 11, 28, 74, 76], ![69, 69, 171, 447, 459], 3272493/10^8, 265008798/10^8⟩
theorem cell4365_ok : cell4365.linearCheck = true ∨ cell4365.check = true :=
  Or.inl (by decide +kernel)

def cell4366 : QuadraticCell :=
  ⟨96, ![11, 11, 28, 74, 77], ![69, 69, 171, 447, 465], 3272493/10^8, 271445778/10^8⟩
theorem cell4366_ok : cell4366.linearCheck = true ∨ cell4366.check = true :=
  Or.inl (by decide +kernel)

def cell4367 : QuadraticCell :=
  ⟨96, ![11, 11, 28, 75, 75], ![69, 69, 171, 453, 453], 3272493/10^8, 265045487/10^8⟩
theorem cell4367_ok : cell4367.linearCheck = true ∨ cell4367.check = true :=
  Or.inl (by decide +kernel)

def cell4368 : QuadraticCell :=
  ⟨96, ![11, 11, 28, 75, 76], ![69, 69, 171, 453, 459], 3272493/10^8, 271543897/10^8⟩
theorem cell4368_ok : cell4368.linearCheck = true ∨ cell4368.check = true :=
  Or.inl (by decide +kernel)

def cell4369 : QuadraticCell :=
  ⟨96, ![11, 11, 28, 75, 77], ![69, 69, 171, 453, 465], 3272493/10^8, 277982276/10^8⟩
theorem cell4369_ok : cell4369.linearCheck = true ∨ cell4369.check = true :=
  Or.inl (by decide +kernel)

def cell4370 : QuadraticCell :=
  ⟨96, ![11, 11, 29, 72, 72], ![69, 69, 177, 435, 435], 3272493/10^8, 219410100/10^8⟩
theorem cell4370_ok : cell4370.linearCheck = true ∨ cell4370.check = true :=
  Or.inl (by decide +kernel)

def cell4371 : QuadraticCell :=
  ⟨96, ![11, 11, 29, 72, 73], ![69, 69, 177, 435, 441], 3272493/10^8, 225936701/10^8⟩
theorem cell4371_ok : cell4371.linearCheck = true ∨ cell4371.check = true :=
  Or.inl (by decide +kernel)

def cell4372 : QuadraticCell :=
  ⟨96, ![11, 11, 29, 74, 77], ![69, 69, 177, 447, 465], 3272493/10^8, 265008798/10^8⟩
theorem cell4372_ok : cell4372.linearCheck = true ∨ cell4372.check = true :=
  Or.inl (by decide +kernel)

def cell4373 : QuadraticCell :=
  ⟨96, ![11, 11, 29, 75, 76], ![69, 69, 177, 453, 459], 3272493/10^8, 265110681/10^8⟩
theorem cell4373_ok : cell4373.linearCheck = true ∨ cell4373.check = true :=
  Or.inl (by decide +kernel)

def cell4374 : QuadraticCell :=
  ⟨96, ![11, 11, 29, 75, 77], ![69, 69, 177, 453, 465], 3272493/10^8, 271543897/10^8⟩
theorem cell4374_ok : cell4374.linearCheck = true ∨ cell4374.check = true :=
  Or.inl (by decide +kernel)

def cell4375 : QuadraticCell :=
  ⟨96, ![11, 11, 30, 72, 72], ![69, 69, 183, 435, 435], 3272493/10^8, 213081950/10^8⟩
theorem cell4375_ok : cell4375.linearCheck = true ∨ cell4375.check = true :=
  Or.inl (by decide +kernel)

def cell4376 : QuadraticCell :=
  ⟨96, ![11, 11, 30, 72, 73], ![69, 69, 183, 435, 441], 3272493/10^8, 219611977/10^8⟩
theorem cell4376_ok : cell4376.linearCheck = true ∨ cell4376.check = true :=
  Or.inl (by decide +kernel)

def cell4377 : QuadraticCell :=
  ⟨96, ![11, 11, 30, 72, 74], ![69, 69, 183, 435, 447], 3272493/10^8, 226155787/10^8⟩
theorem cell4377_ok : cell4377.linearCheck = true ∨ cell4377.check = true :=
  Or.inl (by decide +kernel)

def cell4378 : QuadraticCell :=
  ⟨96, ![11, 11, 30, 73, 73], ![69, 69, 183, 441, 441], 3272493/10^8, 226142802/10^8⟩
theorem cell4378_ok : cell4378.linearCheck = true ∨ cell4378.check = true :=
  Or.inl (by decide +kernel)

def cell4379 : QuadraticCell :=
  ⟨96, ![11, 11, 30, 74, 78], ![69, 69, 183, 447, 471], 3272493/10^8, 265008798/10^8⟩
theorem cell4379_ok : cell4379.linearCheck = true ∨ cell4379.check = true :=
  Or.inl (by decide +kernel)

def cell4380 : QuadraticCell :=
  ⟨96, ![11, 11, 30, 74, 79], ![69, 69, 183, 447, 477], 3272493/10^8, 271240081/10^8⟩
theorem cell4380_ok : cell4380.linearCheck = true ∨ cell4380.check = true :=
  Or.inl (by decide +kernel)

def cell4381 : QuadraticCell :=
  ⟨96, ![11, 11, 30, 75, 77], ![69, 69, 183, 453, 465], 3272493/10^8, 265204078/10^8⟩
theorem cell4381_ok : cell4381.linearCheck = true ∨ cell4381.check = true :=
  Or.inl (by decide +kernel)

def cell4382 : QuadraticCell :=
  ⟨96, ![11, 11, 30, 75, 78], ![69, 69, 183, 453, 471], 3272493/10^8, 271543897/10^8⟩
theorem cell4382_ok : cell4382.linearCheck = true ∨ cell4382.check = true :=
  Or.inl (by decide +kernel)

def cell4383 : QuadraticCell :=
  ⟨96, ![11, 11, 30, 75, 79], ![69, 69, 183, 453, 477], 3272493/10^8, 277777486/10^8⟩
theorem cell4383_ok : cell4383.linearCheck = true ∨ cell4383.check = true :=
  Or.inl (by decide +kernel)

def cell4384 : QuadraticCell :=
  ⟨96, ![11, 11, 30, 76, 76], ![69, 69, 183, 459, 459], 3272493/10^8, 265270614/10^8⟩
theorem cell4384_ok : cell4384.linearCheck = true ∨ cell4384.check = true :=
  Or.inl (by decide +kernel)

def cell4385 : QuadraticCell :=
  ⟨96, ![11, 11, 30, 76, 77], ![69, 69, 183, 459, 465], 3272493/10^8, 271700043/10^8⟩
theorem cell4385_ok : cell4385.linearCheck = true ∨ cell4385.check = true :=
  Or.inl (by decide +kernel)

def cell4386 : QuadraticCell :=
  ⟨96, ![11, 11, 30, 77, 77], ![69, 69, 183, 465, 465], 3272493/10^8, 278134808/10^8⟩
theorem cell4386_ok : cell4386.linearCheck = true ∨ cell4386.check = true :=
  Or.inl (by decide +kernel)

def cell4387 : QuadraticCell :=
  ⟨96, ![11, 11, 31, 72, 72], ![69, 69, 189, 435, 435], 3272493/10^8, 206895089/10^8⟩
theorem cell4387_ok : cell4387.linearCheck = true ∨ cell4387.check = true :=
  Or.inl (by decide +kernel)

def cell4388 : QuadraticCell :=
  ⟨96, ![11, 11, 31, 72, 73], ![69, 69, 189, 435, 441], 3272493/10^8, 213429045/10^8⟩
theorem cell4388_ok : cell4388.linearCheck = true ∨ cell4388.check = true :=
  Or.inl (by decide +kernel)

def cell4389 : QuadraticCell :=
  ⟨96, ![11, 11, 31, 72, 74], ![69, 69, 189, 435, 447], 3272493/10^8, 219972449/10^8⟩
theorem cell4389_ok : cell4389.linearCheck = true ∨ cell4389.check = true :=
  Or.inl (by decide +kernel)

def cell4390 : QuadraticCell :=
  ⟨96, ![11, 11, 31, 72, 75], ![69, 69, 189, 435, 453], 3272493/10^8, 226497678/10^8⟩
theorem cell4390_ok : cell4390.linearCheck = true ∨ cell4390.check = true :=
  Or.inl (by decide +kernel)

def cell4391 : QuadraticCell :=
  ⟨96, ![11, 11, 31, 73, 73], ![69, 69, 189, 441, 441], 3272493/10^8, 219963587/10^8⟩
theorem cell4391_ok : cell4391.linearCheck = true ∨ cell4391.check = true :=
  Or.inl (by decide +kernel)

def cell4392 : QuadraticCell :=
  ⟨96, ![11, 11, 31, 73, 74], ![69, 69, 189, 441, 447], 3272493/10^8, 226506867/10^8⟩
theorem cell4392_ok : cell4392.linearCheck = true ∨ cell4392.check = true :=
  Or.inl (by decide +kernel)

def cell4393 : QuadraticCell :=
  ⟨96, ![11, 11, 31, 74, 79], ![69, 69, 189, 447, 477], 3272493/10^8, 265008798/10^8⟩
theorem cell4393_ok : cell4393.linearCheck = true ∨ cell4393.check = true :=
  Or.inl (by decide +kernel)

def cell4394 : QuadraticCell :=
  ⟨96, ![11, 11, 31, 75, 78], ![69, 69, 189, 453, 471], 3272493/10^8, 265325248/10^8⟩
theorem cell4394_ok : cell4394.linearCheck = true ∨ cell4394.check = true :=
  Or.inl (by decide +kernel)

def cell4395 : QuadraticCell :=
  ⟨96, ![11, 11, 31, 75, 79], ![69, 69, 189, 453, 477], 3272493/10^8, 271543897/10^8⟩
theorem cell4395_ok : cell4395.linearCheck = true ∨ cell4395.check = true :=
  Or.inl (by decide +kernel)

def cell4396 : QuadraticCell :=
  ⟨96, ![11, 11, 31, 76, 77], ![69, 69, 189, 459, 465], 3272493/10^8, 265487806/10^8⟩
theorem cell4396_ok : cell4396.linearCheck = true ∨ cell4396.check = true :=
  Or.inl (by decide +kernel)

def cell4397 : QuadraticCell :=
  ⟨96, ![11, 11, 31, 77, 77], ![69, 69, 189, 465, 465], 3272493/10^8, 271913447/10^8⟩
theorem cell4397_ok : cell4397.linearCheck = true ∨ cell4397.check = true :=
  Or.inl (by decide +kernel)

def cell4398 : QuadraticCell :=
  ⟨96, ![11, 11, 32, 74, 74], ![69, 69, 195, 447, 447], 3272493/10^8, 227050297/10^8⟩
theorem cell4398_ok : cell4398.linearCheck = true ∨ cell4398.check = true :=
  Or.inl (by decide +kernel)

def cell4399 : QuadraticCell :=
  ⟨96, ![11, 11, 32, 75, 79], ![69, 69, 195, 453, 477], 3272493/10^8, 265473638/10^8⟩
theorem cell4399_ok : cell4399.linearCheck = true ∨ cell4399.check = true :=
  Or.inl (by decide +kernel)

def cell4400 : QuadraticCell :=
  ⟨96, ![11, 11, 32, 76, 77], ![69, 69, 195, 459, 465], 3272493/10^8, 259444763/10^8⟩
theorem cell4400_ok : cell4400.linearCheck = true ∨ cell4400.check = true :=
  Or.inr (by decide +kernel)

def cell4401 : QuadraticCell :=
  ⟨96, ![11, 11, 32, 77, 77], ![69, 69, 195, 465, 465], 3272493/10^8, 265858487/10^8⟩
theorem cell4401_ok : cell4401.linearCheck = true ∨ cell4401.check = true :=
  Or.inl (by decide +kernel)

def cell4402 : QuadraticCell :=
  ⟨96, ![11, 11, 33, 74, 74], ![69, 69, 201, 447, 447], 3272493/10^8, 221272110/10^8⟩
theorem cell4402_ok : cell4402.linearCheck = true ∨ cell4402.check = true :=
  Or.inl (by decide +kernel)

def cell4403 : QuadraticCell :=
  ⟨96, ![11, 11, 33, 74, 75], ![69, 69, 201, 447, 453], 3272493/10^8, 227782384/10^8⟩
theorem cell4403_ok : cell4403.linearCheck = true ∨ cell4403.check = true :=
  Or.inl (by decide +kernel)

def cell4404 : QuadraticCell :=
  ⟨96, ![11, 11, 33, 75, 79], ![69, 69, 201, 453, 477], 3272493/10^8, 259605053/10^8⟩
theorem cell4404_ok : cell4404.linearCheck = true ∨ cell4404.check = true :=
  Or.inr (by decide +kernel)

def cell4405 : QuadraticCell :=
  ⟨96, ![11, 11, 33, 77, 77], ![69, 69, 201, 465, 465], 3272493/10^8, 260008367/10^8⟩
theorem cell4405_ok : cell4405.linearCheck = true ∨ cell4405.check = true :=
  Or.inr (by decide +kernel)

def cell4406 : QuadraticCell :=
  ⟨96, ![11, 11, 34, 74, 74], ![69, 69, 207, 447, 447], 3272493/10^8, 215759140/10^8⟩
theorem cell4406_ok : cell4406.linearCheck = true ∨ cell4406.check = true :=
  Or.inl (by decide +kernel)

def cell4407 : QuadraticCell :=
  ⟨96, ![11, 11, 34, 74, 75], ![69, 69, 207, 447, 453], 3272493/10^8, 222258100/10^8⟩
theorem cell4407_ok : cell4407.linearCheck = true ∨ cell4407.check = true :=
  Or.inl (by decide +kernel)

def cell4408 : QuadraticCell :=
  ⟨96, ![11, 11, 34, 75, 75], ![69, 69, 207, 453, 453], 3272493/10^8, 228759619/10^8⟩
theorem cell4408_ok : cell4408.linearCheck = true ∨ cell4408.check = true :=
  Or.inr (by decide +kernel)

def cell4409 : QuadraticCell :=
  ⟨96, ![11, 11, 35, 74, 74], ![69, 69, 213, 447, 447], 3272493/10^8, 210556720/10^8⟩
theorem cell4409_ok : cell4409.linearCheck = true ∨ cell4409.check = true :=
  Or.inl (by decide +kernel)

def cell4410 : QuadraticCell :=
  ⟨96, ![11, 11, 35, 74, 75], ![69, 69, 213, 447, 453], 3272493/10^8, 217040596/10^8⟩
theorem cell4410_ok : cell4410.linearCheck = true ∨ cell4410.check = true :=
  Or.inl (by decide +kernel)

def cell4411 : QuadraticCell :=
  ⟨96, ![11, 11, 35, 75, 75], ![69, 69, 213, 453, 453], 3272493/10^8, 223527965/10^8⟩
theorem cell4411_ok : cell4411.linearCheck = true ∨ cell4411.check = true :=
  Or.inl (by decide +kernel)

def cell4412 : QuadraticCell :=
  ⟨96, ![11, 12, 28, 74, 76], ![69, 75, 171, 447, 459], 3272493/10^8, 261146668/10^8⟩
theorem cell4412_ok : cell4412.linearCheck = true ∨ cell4412.check = true :=
  Or.inr (by decide +kernel)

def cell4413 : QuadraticCell :=
  ⟨96, ![11, 12, 28, 74, 77], ![69, 75, 171, 447, 465], 3272493/10^8, 267605775/10^8⟩
theorem cell4413_ok : cell4413.linearCheck = true ∨ cell4413.check = true :=
  Or.inl (by decide +kernel)

def cell4414 : QuadraticCell :=
  ⟨96, ![11, 12, 28, 75, 75], ![69, 75, 171, 453, 453], 3272493/10^8, 261174788/10^8⟩
theorem cell4414_ok : cell4414.linearCheck = true ∨ cell4414.check = true :=
  Or.inr (by decide +kernel)

def cell4415 : QuadraticCell :=
  ⟨96, ![11, 12, 28, 75, 76], ![69, 75, 171, 453, 459], 3272493/10^8, 267687180/10^8⟩
theorem cell4415_ok : cell4415.linearCheck = true ∨ cell4415.check = true :=
  Or.inl (by decide +kernel)

def cell4416 : QuadraticCell :=
  ⟨96, ![11, 12, 28, 75, 77], ![69, 75, 171, 453, 465], 3272493/10^8, 274147051/10^8⟩
theorem cell4416_ok : cell4416.linearCheck = true ∨ cell4416.check = true :=
  Or.inl (by decide +kernel)

def cell4417 : QuadraticCell :=
  ⟨96, ![11, 12, 29, 74, 77], ![69, 75, 177, 447, 465], 3272493/10^8, 261146668/10^8⟩
theorem cell4417_ok : cell4417.linearCheck = true ∨ cell4417.check = true :=
  Or.inr (by decide +kernel)

def cell4418 : QuadraticCell :=
  ⟨96, ![11, 12, 29, 75, 76], ![69, 75, 177, 453, 459], 3272493/10^8, 261231488/10^8⟩
theorem cell4418_ok : cell4418.linearCheck = true ∨ cell4418.check = true :=
  Or.inr (by decide +kernel)

def cell4419 : QuadraticCell :=
  ⟨96, ![11, 12, 29, 75, 77], ![69, 75, 177, 453, 465], 3272493/10^8, 267687180/10^8⟩
theorem cell4419_ok : cell4419.linearCheck = true ∨ cell4419.check = true :=
  Or.inl (by decide +kernel)

def cell4420 : QuadraticCell :=
  ⟨96, ![11, 12, 30, 72, 74], ![69, 75, 183, 435, 447], 3272493/10^8, 222225154/10^8⟩
theorem cell4420_ok : cell4420.linearCheck = true ∨ cell4420.check = true :=
  Or.inl (by decide +kernel)

def cell4421 : QuadraticCell :=
  ⟨96, ![11, 12, 30, 72, 75], ![69, 75, 183, 435, 453], 3272493/10^8, 228762940/10^8⟩
theorem cell4421_ok : cell4421.linearCheck = true ∨ cell4421.check = true :=
  Or.inr (by decide +kernel)

def cell4422 : QuadraticCell :=
  ⟨96, ![11, 12, 30, 73, 74], ![69, 75, 183, 441, 447], 3272493/10^8, 228744741/10^8⟩
theorem cell4422_ok : cell4422.linearCheck = true ∨ cell4422.check = true :=
  Or.inr (by decide +kernel)

def cell4423 : QuadraticCell :=
  ⟨96, ![11, 12, 30, 75, 77], ![69, 75, 183, 453, 465], 3272493/10^8, 261316504/10^8⟩
theorem cell4423_ok : cell4423.linearCheck = true ∨ cell4423.check = true :=
  Or.inl (by decide +kernel)

def cell4424 : QuadraticCell :=
  ⟨96, ![11, 12, 30, 76, 76], ![69, 75, 183, 459, 459], 3272493/10^8, 261374575/10^8⟩
theorem cell4424_ok : cell4424.linearCheck = true ∨ cell4424.check = true :=
  Or.inl (by decide +kernel)

def cell4425 : QuadraticCell :=
  ⟨96, ![11, 12, 30, 76, 77], ![69, 75, 183, 459, 465], 3272493/10^8, 267826818/10^8⟩
theorem cell4425_ok : cell4425.linearCheck = true ∨ cell4425.check = true :=
  Or.inl (by decide +kernel)

def cell4426 : QuadraticCell :=
  ⟨96, ![11, 12, 30, 77, 77], ![69, 75, 183, 465, 465], 3272493/10^8, 274283400/10^8⟩
theorem cell4426_ok : cell4426.linearCheck = true ∨ cell4426.check = true :=
  Or.inl (by decide +kernel)

def cell4427 : QuadraticCell :=
  ⟨96, ![11, 12, 31, 72, 74], ![69, 75, 189, 435, 447], 3272493/10^8, 215993025/10^8⟩
theorem cell4427_ok : cell4427.linearCheck = true ∨ cell4427.check = true :=
  Or.inl (by decide +kernel)

def cell4428 : QuadraticCell :=
  ⟨96, ![11, 12, 31, 72, 75], ![69, 75, 189, 435, 453], 3272493/10^8, 222528033/10^8⟩
theorem cell4428_ok : cell4428.linearCheck = true ∨ cell4428.check = true :=
  Or.inl (by decide +kernel)

def cell4429 : QuadraticCell :=
  ⟨96, ![11, 12, 31, 73, 74], ![69, 75, 189, 441, 447], 3272493/10^8, 222517416/10^8⟩
theorem cell4429_ok : cell4429.linearCheck = true ∨ cell4429.check = true :=
  Or.inl (by decide +kernel)

def cell4430 : QuadraticCell :=
  ⟨96, ![11, 12, 31, 73, 75], ![69, 75, 189, 441, 453], 3272493/10^8, 229051631/10^8⟩
theorem cell4430_ok : cell4430.linearCheck = true ∨ cell4430.check = true :=
  Or.inr (by decide +kernel)

def cell4431 : QuadraticCell :=
  ⟨96, ![11, 12, 31, 74, 74], ![69, 75, 189, 447, 447], 3272493/10^8, 229060883/10^8⟩
theorem cell4431_ok : cell4431.linearCheck = true ∨ cell4431.check = true :=
  Or.inr (by decide +kernel)

def cell4432 : QuadraticCell :=
  ⟨96, ![11, 12, 31, 76, 77], ![69, 75, 189, 459, 465], 3272493/10^8, 261575219/10^8⟩
theorem cell4432_ok : cell4432.linearCheck = true ∨ cell4432.check = true :=
  Or.inl (by decide +kernel)

def cell4433 : QuadraticCell :=
  ⟨96, ![11, 12, 31, 77, 77], ![69, 75, 189, 465, 465], 3272493/10^8, 268023999/10^8⟩
theorem cell4433_ok : cell4433.linearCheck = true ∨ cell4433.check = true :=
  Or.inl (by decide +kernel)

def cell4434 : QuadraticCell :=
  ⟨96, ![11, 12, 32, 74, 74], ![69, 75, 195, 447, 447], 3272493/10^8, 223003379/10^8⟩
theorem cell4434_ok : cell4434.linearCheck = true ∨ cell4434.check = true :=
  Or.inl (by decide +kernel)

def cell4435 : QuadraticCell :=
  ⟨96, ![11, 12, 32, 74, 75], ![69, 75, 195, 447, 453], 3272493/10^8, 229533261/10^8⟩
theorem cell4435_ok : cell4435.linearCheck = true ∨ cell4435.check = true :=
  Or.inr (by decide +kernel)

def cell4436 : QuadraticCell :=
  ⟨96, ![11, 12, 32, 77, 77], ![69, 75, 195, 465, 465], 3272493/10^8, 261921443/10^8⟩
theorem cell4436_ok : cell4436.linearCheck = true ∨ cell4436.check = true :=
  Or.inl (by decide +kernel)

def cell4437 : QuadraticCell :=
  ⟨96, ![11, 12, 33, 74, 74], ![69, 75, 201, 447, 447], 3272493/10^8, 217155992/10^8⟩
theorem cell4437_ok : cell4437.linearCheck = true ∨ cell4437.check = true :=
  Or.inl (by decide +kernel)

def cell4438 : QuadraticCell :=
  ⟨96, ![11, 12, 33, 74, 75], ![69, 75, 201, 447, 453], 3272493/10^8, 223679708/10^8⟩
theorem cell4438_ok : cell4438.linearCheck = true ∨ cell4438.check = true :=
  Or.inl (by decide +kernel)

def cell4439 : QuadraticCell :=
  ⟨96, ![11, 12, 33, 74, 76], ![69, 75, 201, 447, 459], 3272493/10^8, 230158897/10^8⟩
theorem cell4439_ok : cell4439.linearCheck = true ∨ cell4439.check = true :=
  Or.inr (by decide +kernel)

def cell4440 : QuadraticCell :=
  ⟨96, ![11, 12, 33, 75, 75], ![69, 75, 201, 453, 453], 3272493/10^8, 230204565/10^8⟩
theorem cell4440_ok : cell4440.linearCheck = true ∨ cell4440.check = true :=
  Or.inr (by decide +kernel)

def cell4441 : QuadraticCell :=
  ⟨96, ![11, 12, 34, 74, 76], ![69, 75, 207, 447, 459], 3272493/10^8, 224541803/10^8⟩
theorem cell4441_ok : cell4441.linearCheck = true ∨ cell4441.check = true :=
  Or.inl (by decide +kernel)

def cell4442 : QuadraticCell :=
  ⟨96, ![11, 12, 34, 74, 77], ![69, 75, 207, 447, 465], 3272493/10^8, 230933879/10^8⟩
theorem cell4442_ok : cell4442.linearCheck = true ∨ cell4442.check = true :=
  Or.inr (by decide +kernel)

def cell4443 : QuadraticCell :=
  ⟨96, ![11, 12, 34, 75, 76], ![69, 75, 207, 453, 459], 3272493/10^8, 231061031/10^8⟩
theorem cell4443_ok : cell4443.linearCheck = true ∨ cell4443.check = true :=
  Or.inr (by decide +kernel)

def cell4444 : QuadraticCell :=
  ⟨96, ![11, 12, 35, 74, 76], ![69, 75, 213, 447, 459], 3272493/10^8, 219216260/10^8⟩
theorem cell4444_ok : cell4444.linearCheck = true ∨ cell4444.check = true :=
  Or.inl (by decide +kernel)

def cell4445 : QuadraticCell :=
  ⟨96, ![11, 12, 35, 74, 77], ![69, 75, 213, 447, 465], 3272493/10^8, 225583865/10^8⟩
theorem cell4445_ok : cell4445.linearCheck = true ∨ cell4445.check = true :=
  Or.inl (by decide +kernel)

def cell4446 : QuadraticCell :=
  ⟨96, ![11, 12, 35, 75, 76], ![69, 75, 213, 453, 459], 3272493/10^8, 225725006/10^8⟩
theorem cell4446_ok : cell4446.linearCheck = true ∨ cell4446.check = true :=
  Or.inl (by decide +kernel)

def cell4447 : QuadraticCell :=
  ⟨96, ![11, 12, 36, 74, 76], ![69, 75, 219, 447, 459], 3272493/10^8, 214227637/10^8⟩
theorem cell4447_ok : cell4447.linearCheck = true ∨ cell4447.check = true :=
  Or.inl (by decide +kernel)

def cell4448 : QuadraticCell :=
  ⟨96, ![11, 12, 36, 74, 77], ![69, 75, 219, 447, 465], 3272493/10^8, 220565139/10^8⟩
theorem cell4448_ok : cell4448.linearCheck = true ∨ cell4448.check = true :=
  Or.inl (by decide +kernel)

def cell4449 : QuadraticCell :=
  ⟨96, ![11, 12, 36, 75, 76], ![69, 75, 219, 453, 459], 3272493/10^8, 220722179/10^8⟩
theorem cell4449_ok : cell4449.linearCheck = true ∨ cell4449.check = true :=
  Or.inl (by decide +kernel)

def cell4450 : QuadraticCell :=
  ⟨96, ![11, 12, 36, 75, 77], ![69, 75, 219, 453, 465], 3272493/10^8, 227065390/10^8⟩
theorem cell4450_ok : cell4450.linearCheck = true ∨ cell4450.check = true :=
  Or.inl (by decide +kernel)

def cell4451 : QuadraticCell :=
  ⟨96, ![11, 12, 37, 74, 76], ![69, 75, 225, 447, 459], 3272493/10^8, 209622077/10^8⟩
theorem cell4451_ok : cell4451.linearCheck = true ∨ cell4451.check = true :=
  Or.inl (by decide +kernel)

def cell4452 : QuadraticCell :=
  ⟨96, ![11, 12, 37, 74, 77], ![69, 75, 225, 447, 465], 3272493/10^8, 215923011/10^8⟩
theorem cell4452_ok : cell4452.linearCheck = true ∨ cell4452.check = true :=
  Or.inl (by decide +kernel)

def cell4453 : QuadraticCell :=
  ⟨96, ![11, 12, 37, 75, 76], ![69, 75, 225, 453, 459], 3272493/10^8, 216097826/10^8⟩
theorem cell4453_ok : cell4453.linearCheck = true ∨ cell4453.check = true :=
  Or.inl (by decide +kernel)

def cell4454 : QuadraticCell :=
  ⟨96, ![11, 12, 37, 75, 77], ![69, 75, 225, 453, 465], 3272493/10^8, 222406187/10^8⟩
theorem cell4454_ok : cell4454.linearCheck = true ∨ cell4454.check = true :=
  Or.inl (by decide +kernel)

def cell4455 : QuadraticCell :=
  ⟨96, ![11, 13, 28, 74, 77], ![69, 81, 171, 447, 465], 3272493/10^8, 263526241/10^8⟩
theorem cell4455_ok : cell4455.linearCheck = true ∨ cell4455.check = true :=
  Or.inl (by decide +kernel)

def cell4456 : QuadraticCell :=
  ⟨96, ![11, 13, 28, 75, 76], ![69, 81, 171, 453, 459], 3272493/10^8, 263591238/10^8⟩
theorem cell4456_ok : cell4456.linearCheck = true ∨ cell4456.check = true :=
  Or.inl (by decide +kernel)

def cell4457 : QuadraticCell :=
  ⟨96, ![11, 13, 28, 75, 77], ![69, 81, 171, 453, 465], 3272493/10^8, 270069803/10^8⟩
theorem cell4457_ok : cell4457.linearCheck = true ∨ cell4457.check = true :=
  Or.inl (by decide +kernel)

def cell4458 : QuadraticCell :=
  ⟨96, ![11, 13, 29, 75, 77], ![69, 81, 177, 453, 465], 3272493/10^8, 263591238/10^8⟩
theorem cell4458_ok : cell4458.linearCheck = true ∨ cell4458.check = true :=
  Or.inl (by decide +kernel)

def cell4459 : QuadraticCell :=
  ⟨96, ![11, 13, 30, 72, 74], ![69, 81, 183, 435, 447], 3272493/10^8, 218076854/10^8⟩
theorem cell4459_ok : cell4459.linearCheck = true ∨ cell4459.check = true :=
  Or.inl (by decide +kernel)

def cell4460 : QuadraticCell :=
  ⟨96, ![11, 13, 30, 72, 75], ![69, 81, 183, 435, 453], 3272493/10^8, 224619326/10^8⟩
theorem cell4460_ok : cell4460.linearCheck = true ∨ cell4460.check = true :=
  Or.inl (by decide +kernel)

def cell4461 : QuadraticCell :=
  ⟨96, ![11, 13, 30, 73, 74], ![69, 81, 183, 441, 447], 3272493/10^8, 224582041/10^8⟩
theorem cell4461_ok : cell4461.linearCheck = true ∨ cell4461.check = true :=
  Or.inl (by decide +kernel)

def cell4462 : QuadraticCell :=
  ⟨96, ![11, 13, 30, 76, 77], ![69, 81, 183, 459, 465], 3272493/10^8, 263714651/10^8⟩
theorem cell4462_ok : cell4462.linearCheck = true ∨ cell4462.check = true :=
  Or.inl (by decide +kernel)

def cell4463 : QuadraticCell :=
  ⟨96, ![11, 13, 30, 77, 77], ![69, 81, 183, 465, 465], 3272493/10^8, 270190256/10^8⟩
theorem cell4463_ok : cell4463.linearCheck = true ∨ cell4463.check = true :=
  Or.inl (by decide +kernel)

def cell4464 : QuadraticCell :=
  ⟨96, ![11, 13, 31, 72, 74], ![69, 81, 189, 435, 447], 3272493/10^8, 211800038/10^8⟩
theorem cell4464_ok : cell4464.linearCheck = true ∨ cell4464.check = true :=
  Or.inl (by decide +kernel)

def cell4465 : QuadraticCell :=
  ⟨96, ![11, 13, 31, 72, 75], ![69, 81, 189, 435, 453], 3272493/10^8, 218341152/10^8⟩
theorem cell4465_ok : cell4465.linearCheck = true ∨ cell4465.check = true :=
  Or.inl (by decide +kernel)

def cell4466 : QuadraticCell :=
  ⟨96, ![11, 13, 31, 73, 74], ![69, 81, 189, 441, 447], 3272493/10^8, 218311042/10^8⟩
theorem cell4466_ok : cell4466.linearCheck = true ∨ cell4466.check = true :=
  Or.inl (by decide +kernel)

def cell4467 : QuadraticCell :=
  ⟨96, ![11, 13, 31, 73, 75], ![69, 81, 189, 441, 453], 3272493/10^8, 224851560/10^8⟩
theorem cell4467_ok : cell4467.linearCheck = true ∨ cell4467.check = true :=
  Or.inl (by decide +kernel)

def cell4468 : QuadraticCell :=
  ⟨96, ![11, 13, 31, 74, 74], ![69, 81, 189, 447, 447], 3272493/10^8, 224851352/10^8⟩
theorem cell4468_ok : cell4468.linearCheck = true ∨ cell4468.check = true :=
  Or.inl (by decide +kernel)

def cell4469 : QuadraticCell :=
  ⟨96, ![11, 13, 31, 77, 77], ![69, 81, 189, 465, 465], 3272493/10^8, 263895868/10^8⟩
theorem cell4469_ok : cell4469.linearCheck = true ∨ cell4469.check = true :=
  Or.inl (by decide +kernel)

def cell4470 : QuadraticCell :=
  ⟨96, ![11, 13, 32, 74, 74], ![69, 81, 195, 447, 447], 3272493/10^8, 218740208/10^8⟩
theorem cell4470_ok : cell4470.linearCheck = true ∨ cell4470.check = true :=
  Or.inl (by decide +kernel)

def cell4471 : QuadraticCell :=
  ⟨96, ![11, 13, 32, 74, 75], ![69, 81, 195, 447, 453], 3272493/10^8, 225277946/10^8⟩
theorem cell4471_ok : cell4471.linearCheck = true ∨ cell4471.check = true :=
  Or.inl (by decide +kernel)

def cell4472 : QuadraticCell :=
  ⟨96, ![11, 13, 33, 74, 74], ![69, 81, 201, 447, 447], 3272493/10^8, 212827775/10^8⟩
theorem cell4472_ok : cell4472.linearCheck = true ∨ cell4472.check = true :=
  Or.inl (by decide +kernel)

def cell4473 : QuadraticCell :=
  ⟨96, ![11, 13, 33, 74, 75], ![69, 81, 201, 447, 453], 3272493/10^8, 219361375/10^8⟩
theorem cell4473_ok : cell4473.linearCheck = true ∨ cell4473.check = true :=
  Or.inl (by decide +kernel)

def cell4474 : QuadraticCell :=
  ⟨96, ![11, 13, 33, 74, 76], ![69, 81, 201, 447, 459], 3272493/10^8, 225859111/10^8⟩
theorem cell4474_ok : cell4474.linearCheck = true ∨ cell4474.check = true :=
  Or.inl (by decide +kernel)

def cell4475 : QuadraticCell :=
  ⟨96, ![11, 13, 33, 75, 75], ![69, 81, 201, 453, 453], 3272493/10^8, 225895566/10^8⟩
theorem cell4475_ok : cell4475.linearCheck = true ∨ cell4475.check = true :=
  Or.inl (by decide +kernel)

def cell4476 : QuadraticCell :=
  ⟨96, ![11, 13, 34, 74, 76], ![69, 81, 207, 447, 459], 3272493/10^8, 220170275/10^8⟩
theorem cell4476_ok : cell4476.linearCheck = true ∨ cell4476.check = true :=
  Or.inl (by decide +kernel)

def cell4477 : QuadraticCell :=
  ⟨96, ![11, 13, 34, 74, 77], ![69, 81, 207, 447, 465], 3272493/10^8, 226591181/10^8⟩
theorem cell4477_ok : cell4477.linearCheck = true ∨ cell4477.check = true :=
  Or.inl (by decide +kernel)

def cell4478 : QuadraticCell :=
  ⟨96, ![11, 13, 34, 75, 76], ![69, 81, 207, 453, 459], 3272493/10^8, 226700226/10^8⟩
theorem cell4478_ok : cell4478.linearCheck = true ∨ cell4478.check = true :=
  Or.inl (by decide +kernel)

def cell4479 : QuadraticCell :=
  ⟨96, ![11, 13, 35, 74, 76], ![69, 81, 213, 447, 459], 3272493/10^8, 214762371/10^8⟩
theorem cell4479_ok : cell4479.linearCheck = true ∨ cell4479.check = true :=
  Or.inl (by decide +kernel)

def cell4480 : QuadraticCell :=
  ⟨96, ![11, 13, 35, 74, 77], ![69, 81, 213, 447, 465], 3272493/10^8, 221161402/10^8⟩
theorem cell4480_ok : cell4480.linearCheck = true ∨ cell4480.check = true :=
  Or.inl (by decide +kernel)

def cell4481 : QuadraticCell :=
  ⟨96, ![11, 13, 35, 75, 76], ![69, 81, 213, 453, 459], 3272493/10^8, 221284318/10^8⟩
theorem cell4481_ok : cell4481.linearCheck = true ∨ cell4481.check = true :=
  Or.inl (by decide +kernel)

def cell4482 : QuadraticCell :=
  ⟨96, ![11, 13, 35, 75, 77], ![69, 81, 213, 453, 465], 3272493/10^8, 227686516/10^8⟩
theorem cell4482_ok : cell4482.linearCheck = true ∨ cell4482.check = true :=
  Or.inl (by decide +kernel)

def cell4483 : QuadraticCell :=
  ⟨96, ![11, 13, 35, 76, 76], ![69, 81, 213, 459, 459], 3272493/10^8, 227760494/10^8⟩
theorem cell4483_ok : cell4483.linearCheck = true ∨ cell4483.check = true :=
  Or.inl (by decide +kernel)

def cell4484 : QuadraticCell :=
  ⟨96, ![11, 13, 36, 74, 76], ![69, 81, 219, 447, 459], 3272493/10^8, 209681160/10^8⟩
theorem cell4484_ok : cell4484.linearCheck = true ∨ cell4484.check = true :=
  Or.inl (by decide +kernel)

def cell4485 : QuadraticCell :=
  ⟨96, ![11, 13, 36, 74, 77], ![69, 81, 219, 447, 465], 3272493/10^8, 216052928/10^8⟩
theorem cell4485_ok : cell4485.linearCheck = true ∨ cell4485.check = true :=
  Or.inl (by decide +kernel)

def cell4486 : QuadraticCell :=
  ⟨96, ![11, 13, 36, 75, 76], ![69, 81, 219, 453, 459], 3272493/10^8, 216191704/10^8⟩
theorem cell4486_ok : cell4486.linearCheck = true ∨ cell4486.check = true :=
  Or.inl (by decide +kernel)

def cell4487 : QuadraticCell :=
  ⟨96, ![11, 13, 36, 75, 77], ![69, 81, 219, 453, 465], 3272493/10^8, 222567837/10^8⟩
theorem cell4487_ok : cell4487.linearCheck = true ∨ cell4487.check = true :=
  Or.inl (by decide +kernel)

def cell4488 : QuadraticCell :=
  ⟨96, ![11, 13, 37, 74, 76], ![69, 81, 225, 447, 459], 3272493/10^8, 204973471/10^8⟩
theorem cell4488_ok : cell4488.linearCheck = true ∨ cell4488.check = true :=
  Or.inl (by decide +kernel)

def cell4489 : QuadraticCell :=
  ⟨96, ![11, 13, 37, 74, 77], ![69, 81, 225, 447, 465], 3272493/10^8, 211311698/10^8⟩
theorem cell4489_ok : cell4489.linearCheck = true ∨ cell4489.check = true :=
  Or.inl (by decide +kernel)

def cell4490 : QuadraticCell :=
  ⟨96, ![11, 13, 37, 75, 76], ![69, 81, 225, 453, 459], 3272493/10^8, 211468302/10^8⟩
theorem cell4490_ok : cell4490.linearCheck = true ∨ cell4490.check = true :=
  Or.inl (by decide +kernel)

def cell4491 : QuadraticCell :=
  ⟨96, ![11, 13, 37, 75, 77], ![69, 81, 225, 453, 465], 3272493/10^8, 217812449/10^8⟩
theorem cell4491_ok : cell4491.linearCheck = true ∨ cell4491.check = true :=
  Or.inl (by decide +kernel)

def cell4492 : QuadraticCell :=
  ⟨96, ![11, 14, 30, 74, 74], ![69, 87, 183, 447, 447], 3272493/10^8, 226735297/10^8⟩
theorem cell4492_ok : cell4492.linearCheck = true ∨ cell4492.check = true :=
  Or.inl (by decide +kernel)

def cell4493 : QuadraticCell :=
  ⟨96, ![11, 14, 31, 74, 74], ![69, 87, 189, 447, 447], 3272493/10^8, 220427525/10^8⟩
theorem cell4493_ok : cell4493.linearCheck = true ∨ cell4493.check = true :=
  Or.inl (by decide +kernel)

def cell4494 : QuadraticCell :=
  ⟨96, ![11, 14, 31, 74, 75], ![69, 87, 189, 447, 453], 3272493/10^8, 226970919/10^8⟩
theorem cell4494_ok : cell4494.linearCheck = true ∨ cell4494.check = true :=
  Or.inl (by decide +kernel)

def cell4495 : QuadraticCell :=
  ⟨96, ![11, 14, 32, 74, 74], ![69, 87, 195, 447, 447], 3272493/10^8, 214266694/10^8⟩
theorem cell4495_ok : cell4495.linearCheck = true ∨ cell4495.check = true :=
  Or.inl (by decide +kernel)

def cell4496 : QuadraticCell :=
  ⟨96, ![11, 14, 32, 74, 75], ![69, 87, 195, 447, 453], 3272493/10^8, 220809018/10^8⟩
theorem cell4496_ok : cell4496.linearCheck = true ∨ cell4496.check = true :=
  Or.inl (by decide +kernel)

def cell4497 : QuadraticCell :=
  ⟨96, ![11, 14, 32, 75, 75], ![69, 87, 195, 453, 453], 3272493/10^8, 227351428/10^8⟩
theorem cell4497_ok : cell4497.linearCheck = true ∨ cell4497.check = true :=
  Or.inl (by decide +kernel)

def cell4498 : QuadraticCell :=
  ⟨96, ![11, 14, 33, 74, 74], ![69, 87, 201, 447, 447], 3272493/10^8, 208293372/10^8⟩
theorem cell4498_ok : cell4498.linearCheck = true ∨ cell4498.check = true :=
  Or.inl (by decide +kernel)

def cell4499 : QuadraticCell :=
  ⟨96, ![11, 14, 33, 74, 75], ![69, 87, 201, 447, 453], 3272493/10^8, 214833450/10^8⟩
theorem cell4499_ok : cell4499.linearCheck = true ∨ cell4499.check = true :=
  Or.inl (by decide +kernel)

def cell4500 : QuadraticCell :=
  ⟨96, ![11, 14, 33, 75, 75], ![69, 87, 201, 453, 453], 3272493/10^8, 221373749/10^8⟩
theorem cell4500_ok : cell4500.linearCheck = true ∨ cell4500.check = true :=
  Or.inl (by decide +kernel)

def cell4501 : QuadraticCell :=
  ⟨96, ![11, 15, 30, 74, 74], ![69, 93, 183, 447, 447], 3272493/10^8, 222138678/10^8⟩
theorem cell4501_ok : cell4501.linearCheck = true ∨ cell4501.check = true :=
  Or.inl (by decide +kernel)

def cell4502 : QuadraticCell :=
  ⟨96, ![11, 15, 30, 74, 75], ![69, 93, 183, 447, 453], 3272493/10^8, 228681575/10^8⟩
theorem cell4502_ok : cell4502.linearCheck = true ∨ cell4502.check = true :=
  Or.inr (by decide +kernel)

def cell4503 : QuadraticCell :=
  ⟨96, ![11, 15, 31, 74, 74], ![69, 93, 189, 447, 447], 3272493/10^8, 215795767/10^8⟩
theorem cell4503_ok : cell4503.linearCheck = true ∨ cell4503.check = true :=
  Or.inl (by decide +kernel)

def cell4504 : QuadraticCell :=
  ⟨96, ![11, 15, 31, 74, 75], ![69, 93, 189, 447, 453], 3272493/10^8, 222339287/10^8⟩
theorem cell4504_ok : cell4504.linearCheck = true ∨ cell4504.check = true :=
  Or.inl (by decide +kernel)

def cell4505 : QuadraticCell :=
  ⟨96, ![11, 15, 31, 75, 75], ![69, 93, 189, 453, 453], 3272493/10^8, 228882824/10^8⟩
theorem cell4505_ok : cell4505.linearCheck = true ∨ cell4505.check = true :=
  Or.inr (by decide +kernel)

def cell4506 : QuadraticCell :=
  ⟨96, ![11, 15, 32, 74, 74], ![69, 93, 195, 447, 447], 3272493/10^8, 209589155/10^8⟩
theorem cell4506_ok : cell4506.linearCheck = true ∨ cell4506.check = true :=
  Or.inl (by decide +kernel)

def cell4507 : QuadraticCell :=
  ⟨96, ![11, 15, 32, 74, 75], ![69, 93, 195, 447, 453], 3272493/10^8, 216132972/10^8⟩
theorem cell4507_ok : cell4507.linearCheck = true ∨ cell4507.check = true :=
  Or.inl (by decide +kernel)

def cell4508 : QuadraticCell :=
  ⟨96, ![11, 15, 32, 75, 75], ![69, 93, 195, 453, 453], 3272493/10^8, 222676788/10^8⟩
theorem cell4508_ok : cell4508.linearCheck = true ∨ cell4508.check = true :=
  Or.inl (by decide +kernel)

def cell4509 : QuadraticCell :=
  ⟨96, ![11, 15, 33, 74, 74], ![69, 93, 201, 447, 447], 3272493/10^8, 203559084/10^8⟩
theorem cell4509_ok : cell4509.linearCheck = true ∨ cell4509.check = true :=
  Or.inl (by decide +kernel)

def cell4510 : QuadraticCell :=
  ⟨96, ![11, 15, 33, 74, 75], ![69, 93, 201, 447, 453], 3272493/10^8, 210102414/10^8⟩
theorem cell4510_ok : cell4510.linearCheck = true ∨ cell4510.check = true :=
  Or.inl (by decide +kernel)

def cell4511 : QuadraticCell :=
  ⟨96, ![11, 15, 33, 75, 75], ![69, 93, 201, 453, 453], 3272493/10^8, 216645773/10^8⟩
theorem cell4511_ok : cell4511.linearCheck = true ∨ cell4511.check = true :=
  Or.inl (by decide +kernel)

def cell4512 : QuadraticCell :=
  ⟨96, ![12, 12, 30, 76, 77], ![75, 75, 183, 459, 465], 3272493/10^8, 264058968/10^8⟩
theorem cell4512_ok : cell4512.linearCheck = true ∨ cell4512.check = true :=
  Or.inl (by decide +kernel)

def cell4513 : QuadraticCell :=
  ⟨96, ![12, 12, 30, 77, 77], ![75, 75, 183, 465, 465], 3272493/10^8, 270535467/10^8⟩
theorem cell4513_ok : cell4513.linearCheck = true ∨ cell4513.check = true :=
  Or.inl (by decide +kernel)

def cell4514 : QuadraticCell :=
  ⟨96, ![12, 12, 31, 74, 74], ![75, 75, 189, 447, 447], 3272493/10^8, 225191108/10^8⟩
theorem cell4514_ok : cell4514.linearCheck = true ∨ cell4514.check = true :=
  Or.inl (by decide +kernel)

def cell4515 : QuadraticCell :=
  ⟨96, ![12, 12, 31, 77, 77], ![75, 75, 189, 465, 465], 3272493/10^8, 264239377/10^8⟩
theorem cell4515_ok : cell4515.linearCheck = true ∨ cell4515.check = true :=
  Or.inl (by decide +kernel)

def cell4516 : QuadraticCell :=
  ⟨96, ![12, 12, 32, 72, 76], ![75, 75, 195, 435, 459], 3272493/10^8, 219067096/10^8⟩
theorem cell4516_ok : cell4516.linearCheck = true ∨ cell4516.check = true :=
  Or.inl (by decide +kernel)

def cell4517 : QuadraticCell :=
  ⟨96, ![12, 12, 32, 72, 77], ![75, 75, 195, 435, 465], 3272493/10^8, 225523944/10^8⟩
theorem cell4517_ok : cell4517.linearCheck = true ∨ cell4517.check = true :=
  Or.inl (by decide +kernel)

def cell4518 : QuadraticCell :=
  ⟨96, ![12, 12, 32, 73, 76], ![75, 75, 195, 441, 459], 3272493/10^8, 225581548/10^8⟩
theorem cell4518_ok : cell4518.linearCheck = true ∨ cell4518.check = true :=
  Or.inl (by decide +kernel)

def cell4519 : QuadraticCell :=
  ⟨96, ![12, 12, 32, 74, 74], ![75, 75, 195, 447, 447], 3272493/10^8, 219077201/10^8⟩
theorem cell4519_ok : cell4519.linearCheck = true ∨ cell4519.check = true :=
  Or.inl (by decide +kernel)

def cell4520 : QuadraticCell :=
  ⟨96, ![12, 12, 32, 74, 75], ![75, 75, 195, 447, 453], 3272493/10^8, 225615270/10^8⟩
theorem cell4520_ok : cell4520.linearCheck = true ∨ cell4520.check = true :=
  Or.inl (by decide +kernel)

def cell4521 : QuadraticCell :=
  ⟨96, ![12, 12, 32, 76, 79], ![75, 75, 195, 459, 477], 3272493/10^8, 264293696/10^8⟩
theorem cell4521_ok : cell4521.linearCheck = true ∨ cell4521.check = true :=
  Or.inl (by decide +kernel)

def cell4522 : QuadraticCell :=
  ⟨96, ![12, 12, 32, 77, 78], ![75, 75, 195, 465, 471], 3272493/10^8, 264476708/10^8⟩
theorem cell4522_ok : cell4522.linearCheck = true ∨ cell4522.check = true :=
  Or.inl (by decide +kernel)

def cell4523 : QuadraticCell :=
  ⟨96, ![12, 12, 32, 77, 79], ![75, 75, 195, 465, 477], 3272493/10^8, 270767280/10^8⟩
theorem cell4523_ok : cell4523.linearCheck = true ∨ cell4523.check = true :=
  Or.inl (by decide +kernel)

def cell4524 : QuadraticCell :=
  ⟨96, ![12, 12, 32, 78, 78], ![75, 75, 195, 471, 471], 3272493/10^8, 270870650/10^8⟩
theorem cell4524_ok : cell4524.linearCheck = true ∨ cell4524.check = true :=
  Or.inl (by decide +kernel)

def cell4525 : QuadraticCell :=
  ⟨96, ![12, 12, 32, 78, 79], ![75, 75, 195, 471, 477], 3272493/10^8, 277170271/10^8⟩
theorem cell4525_ok : cell4525.linearCheck = true ∨ cell4525.check = true :=
  Or.inl (by decide +kernel)

def cell4526 : QuadraticCell :=
  ⟨96, ![12, 12, 32, 79, 79], ![75, 75, 195, 477, 477], 3272493/10^8, 283480956/10^8⟩
theorem cell4526_ok : cell4526.linearCheck = true ∨ cell4526.check = true :=
  Or.inl (by decide +kernel)

def cell4527 : QuadraticCell :=
  ⟨96, ![12, 12, 33, 72, 76], ![75, 75, 201, 435, 459], 3272493/10^8, 213129248/10^8⟩
theorem cell4527_ok : cell4527.linearCheck = true ∨ cell4527.check = true :=
  Or.inl (by decide +kernel)

def cell4528 : QuadraticCell :=
  ⟨96, ![12, 12, 33, 72, 77], ![75, 75, 201, 435, 465], 3272493/10^8, 219572331/10^8⟩
theorem cell4528_ok : cell4528.linearCheck = true ∨ cell4528.check = true :=
  Or.inl (by decide +kernel)

def cell4529 : QuadraticCell :=
  ⟨96, ![12, 12, 33, 73, 76], ![75, 75, 201, 441, 459], 3272493/10^8, 219650972/10^8⟩
theorem cell4529_ok : cell4529.linearCheck = true ∨ cell4529.check = true :=
  Or.inl (by decide +kernel)

def cell4530 : QuadraticCell :=
  ⟨96, ![12, 12, 33, 73, 77], ![75, 75, 201, 441, 465], 3272493/10^8, 226091146/10^8⟩
theorem cell4530_ok : cell4530.linearCheck = true ∨ cell4530.check = true :=
  Or.inl (by decide +kernel)

def cell4531 : QuadraticCell :=
  ⟨96, ![12, 12, 33, 74, 74], ![75, 75, 201, 447, 447], 3272493/10^8, 213161313/10^8⟩
theorem cell4531_ok : cell4531.linearCheck = true ∨ cell4531.check = true :=
  Or.inl (by decide +kernel)

def cell4532 : QuadraticCell :=
  ⟨96, ![12, 12, 33, 74, 75], ![75, 75, 201, 447, 453], 3272493/10^8, 219695361/10^8⟩
theorem cell4532_ok : cell4532.linearCheck = true ∨ cell4532.check = true :=
  Or.inl (by decide +kernel)

def cell4533 : QuadraticCell :=
  ⟨96, ![12, 12, 33, 74, 76], ![75, 75, 201, 447, 459], 3272493/10^8, 226194024/10^8⟩
theorem cell4533_ok : cell4533.linearCheck = true ∨ cell4533.check = true :=
  Or.inl (by decide +kernel)

def cell4534 : QuadraticCell :=
  ⟨96, ![12, 12, 33, 75, 75], ![75, 75, 201, 453, 453], 3272493/10^8, 226229974/10^8⟩
theorem cell4534_ok : cell4534.linearCheck = true ∨ cell4534.check = true :=
  Or.inl (by decide +kernel)

def cell4535 : QuadraticCell :=
  ⟨96, ![12, 12, 33, 77, 79], ![75, 75, 201, 465, 477], 3272493/10^8, 264769794/10^8⟩
theorem cell4535_ok : cell4535.linearCheck = true ∨ cell4535.check = true :=
  Or.inl (by decide +kernel)

def cell4536 : QuadraticCell :=
  ⟨96, ![12, 12, 33, 78, 78], ![75, 75, 201, 471, 471], 3272493/10^8, 264877229/10^8⟩
theorem cell4536_ok : cell4536.linearCheck = true ∨ cell4536.check = true :=
  Or.inl (by decide +kernel)

def cell4537 : QuadraticCell :=
  ⟨96, ![12, 12, 33, 78, 79], ![75, 75, 201, 471, 477], 3272493/10^8, 271159522/10^8⟩
theorem cell4537_ok : cell4537.linearCheck = true ∨ cell4537.check = true :=
  Or.inl (by decide +kernel)

def cell4538 : QuadraticCell :=
  ⟨96, ![12, 12, 33, 79, 79], ![75, 75, 201, 477, 477], 3272493/10^8, 277453904/10^8⟩
theorem cell4538_ok : cell4538.linearCheck = true ∨ cell4538.check = true :=
  Or.inl (by decide +kernel)

def cell4539 : QuadraticCell :=
  ⟨96, ![12, 12, 34, 74, 76], ![75, 75, 207, 447, 459], 3272493/10^8, 220501289/10^8⟩
theorem cell4539_ok : cell4539.linearCheck = true ∨ cell4539.check = true :=
  Or.inl (by decide +kernel)

def cell4540 : QuadraticCell :=
  ⟨96, ![12, 12, 34, 74, 77], ![75, 75, 207, 447, 465], 3272493/10^8, 226923720/10^8⟩
theorem cell4540_ok : cell4540.linearCheck = true ∨ cell4540.check = true :=
  Or.inl (by decide +kernel)

def cell4541 : QuadraticCell :=
  ⟨96, ![12, 12, 34, 75, 76], ![75, 75, 207, 453, 459], 3272493/10^8, 227031753/10^8⟩
theorem cell4541_ok : cell4541.linearCheck = true ∨ cell4541.check = true :=
  Or.inl (by decide +kernel)

def cell4542 : QuadraticCell :=
  ⟨96, ![12, 12, 34, 78, 79], ![75, 75, 207, 471, 477], 3272493/10^8, 265361999/10^8⟩
theorem cell4542_ok : cell4542.linearCheck = true ∨ cell4542.check = true :=
  Or.inl (by decide +kernel)

def cell4543 : QuadraticCell :=
  ⟨96, ![12, 12, 34, 79, 79], ![75, 75, 207, 477, 477], 3272493/10^8, 271636109/10^8⟩
theorem cell4543_ok : cell4543.linearCheck = true ∨ cell4543.check = true :=
  Or.inl (by decide +kernel)

def cell4544 : QuadraticCell :=
  ⟨96, ![12, 12, 35, 74, 76], ![75, 75, 213, 447, 459], 3272493/10^8, 215088743/10^8⟩
theorem cell4544_ok : cell4544.linearCheck = true ∨ cell4544.check = true :=
  Or.inl (by decide +kernel)

def cell4545 : QuadraticCell :=
  ⟨96, ![12, 12, 35, 74, 77], ![75, 75, 213, 447, 465], 3272493/10^8, 221489502/10^8⟩
theorem cell4545_ok : cell4545.linearCheck = true ∨ cell4545.check = true :=
  Or.inl (by decide +kernel)

def cell4546 : QuadraticCell :=
  ⟨96, ![12, 12, 35, 75, 76], ![75, 75, 213, 453, 459], 3272493/10^8, 221611363/10^8⟩
theorem cell4546_ok : cell4546.linearCheck = true ∨ cell4546.check = true :=
  Or.inl (by decide +kernel)

def cell4547 : QuadraticCell :=
  ⟨96, ![12, 12, 35, 75, 77], ![75, 75, 213, 453, 465], 3272493/10^8, 228015217/10^8⟩
theorem cell4547_ok : cell4547.linearCheck = true ∨ cell4547.check = true :=
  Or.inl (by decide +kernel)

def cell4548 : QuadraticCell :=
  ⟨96, ![12, 12, 35, 76, 76], ![75, 75, 213, 459, 459], 3272493/10^8, 228088687/10^8⟩
theorem cell4548_ok : cell4548.linearCheck = true ∨ cell4548.check = true :=
  Or.inl (by decide +kernel)

def cell4549 : QuadraticCell :=
  ⟨96, ![12, 12, 35, 78, 79], ![75, 75, 213, 471, 477], 3272493/10^8, 259817610/10^8⟩
theorem cell4549_ok : cell4549.linearCheck = true ∨ cell4549.check = true :=
  Or.inr (by decide +kernel)

def cell4550 : QuadraticCell :=
  ⟨96, ![12, 12, 35, 79, 79], ![75, 75, 213, 477, 477], 3272493/10^8, 266067005/10^8⟩
theorem cell4550_ok : cell4550.linearCheck = true ∨ cell4550.check = true :=
  Or.inl (by decide +kernel)

def cell4551 : QuadraticCell :=
  ⟨96, ![12, 12, 36, 76, 76], ![75, 75, 219, 459, 459], 3272493/10^8, 222972603/10^8⟩
theorem cell4551_ok : cell4551.linearCheck = true ∨ cell4551.check = true :=
  Or.inl (by decide +kernel)

def cell4552 : QuadraticCell :=
  ⟨96, ![12, 12, 36, 76, 77], ![75, 75, 219, 459, 465], 3272493/10^8, 229357305/10^8⟩
theorem cell4552_ok : cell4552.linearCheck = true ∨ cell4552.check = true :=
  Or.inr (by decide +kernel)

def cell4553 : QuadraticCell :=
  ⟨96, ![12, 12, 37, 76, 76], ![75, 75, 225, 459, 459], 3272493/10^8, 218219983/10^8⟩
theorem cell4553_ok : cell4553.linearCheck = true ∨ cell4553.check = true :=
  Or.inl (by decide +kernel)

def cell4554 : QuadraticCell :=
  ⟨96, ![12, 12, 37, 76, 77], ![75, 75, 225, 459, 465], 3272493/10^8, 224574672/10^8⟩
theorem cell4554_ok : cell4554.linearCheck = true ∨ cell4554.check = true :=
  Or.inl (by decide +kernel)

def cell4555 : QuadraticCell :=
  ⟨96, ![12, 12, 37, 77, 77], ![75, 75, 225, 465, 465], 3272493/10^8, 230939924/10^8⟩
theorem cell4555_ok : cell4555.linearCheck = true ∨ cell4555.check = true :=
  Or.inr (by decide +kernel)

def cell4556 : QuadraticCell :=
  ⟨96, ![12, 13, 30, 74, 74], ![75, 81, 183, 447, 447], 3272493/10^8, 227413033/10^8⟩
theorem cell4556_ok : cell4556.linearCheck = true ∨ cell4556.check = true :=
  Or.inl (by decide +kernel)

def cell4557 : QuadraticCell :=
  ⟨96, ![12, 13, 30, 76, 77], ![75, 81, 183, 459, 465], 3272493/10^8, 260051554/10^8⟩
theorem cell4557_ok : cell4557.linearCheck = true ∨ cell4557.check = true :=
  Or.inr (by decide +kernel)

def cell4558 : QuadraticCell :=
  ⟨96, ![12, 13, 30, 77, 77], ![75, 81, 183, 465, 465], 3272493/10^8, 266545098/10^8⟩
theorem cell4558_ok : cell4558.linearCheck = true ∨ cell4558.check = true :=
  Or.inl (by decide +kernel)

def cell4559 : QuadraticCell :=
  ⟨96, ![12, 13, 31, 74, 74], ![75, 81, 189, 447, 447], 3272493/10^8, 221101191/10^8⟩
theorem cell4559_ok : cell4559.linearCheck = true ∨ cell4559.check = true :=
  Or.inl (by decide +kernel)

def cell4560 : QuadraticCell :=
  ⟨96, ![12, 13, 31, 74, 75], ![75, 81, 189, 447, 453], 3272493/10^8, 227644743/10^8⟩
theorem cell4560_ok : cell4560.linearCheck = true ∨ cell4560.check = true :=
  Or.inl (by decide +kernel)

def cell4561 : QuadraticCell :=
  ⟨96, ![12, 13, 31, 77, 77], ![75, 81, 189, 465, 465], 3272493/10^8, 260215436/10^8⟩
theorem cell4561_ok : cell4561.linearCheck = true ∨ cell4561.check = true :=
  Or.inr (by decide +kernel)

def cell4562 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 72, 76], ![75, 81, 195, 435, 459], 3272493/10^8, 214964960/10^8⟩
theorem cell4562_ok : cell4562.linearCheck = true ∨ cell4562.check = true :=
  Or.inl (by decide +kernel)

def cell4563 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 72, 77], ![75, 81, 195, 435, 465], 3272493/10^8, 221444732/10^8⟩
theorem cell4563_ok : cell4563.linearCheck = true ∨ cell4563.check = true :=
  Or.inl (by decide +kernel)

def cell4564 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 73, 76], ![75, 81, 195, 441, 459], 3272493/10^8, 221463354/10^8⟩
theorem cell4564_ok : cell4564.linearCheck = true ∨ cell4564.check = true :=
  Or.inl (by decide +kernel)

def cell4565 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 73, 77], ![75, 81, 195, 441, 465], 3272493/10^8, 227939855/10^8⟩
theorem cell4565_ok : cell4565.linearCheck = true ∨ cell4565.check = true :=
  Or.inl (by decide +kernel)

def cell4566 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 74, 74], ![75, 81, 195, 447, 447], 3272493/10^8, 214934992/10^8⟩
theorem cell4566_ok : cell4566.linearCheck = true ∨ cell4566.check = true :=
  Or.inl (by decide +kernel)

def cell4567 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 74, 75], ![75, 81, 195, 447, 453], 3272493/10^8, 221477640/10^8⟩
theorem cell4567_ok : cell4567.linearCheck = true ∨ cell4567.check = true :=
  Or.inl (by decide +kernel)

def cell4568 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 74, 76], ![75, 81, 195, 447, 459], 3272493/10^8, 227999006/10^8⟩
theorem cell4568_ok : cell4568.linearCheck = true ∨ cell4568.check = true :=
  Or.inl (by decide +kernel)

def cell4569 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 75, 75], ![75, 81, 195, 453, 453], 3272493/10^8, 228020354/10^8⟩
theorem cell4569_ok : cell4569.linearCheck = true ∨ cell4569.check = true :=
  Or.inl (by decide +kernel)

def cell4570 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 76, 79], ![75, 81, 195, 459, 477], 3272493/10^8, 260270013/10^8⟩
theorem cell4570_ok : cell4570.linearCheck = true ∨ cell4570.check = true :=
  Or.inr (by decide +kernel)

def cell4571 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 77, 78], ![75, 81, 195, 465, 471], 3272493/10^8, 260436565/10^8⟩
theorem cell4571_ok : cell4571.linearCheck = true ∨ cell4571.check = true :=
  Or.inr (by decide +kernel)

def cell4572 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 77, 79], ![75, 81, 195, 465, 477], 3272493/10^8, 266760980/10^8⟩
theorem cell4572_ok : cell4572.linearCheck = true ∨ cell4572.check = true :=
  Or.inl (by decide +kernel)

def cell4573 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 78, 78], ![75, 81, 195, 471, 471], 3272493/10^8, 266856338/10^8⟩
theorem cell4573_ok : cell4573.linearCheck = true ∨ cell4573.check = true :=
  Or.inl (by decide +kernel)

def cell4574 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 78, 79], ![75, 81, 195, 471, 477], 3272493/10^8, 273188545/10^8⟩
theorem cell4574_ok : cell4574.linearCheck = true ∨ cell4574.check = true :=
  Or.inl (by decide +kernel)

def cell4575 : QuadraticCell :=
  ⟨96, ![12, 13, 32, 79, 79], ![75, 81, 195, 477, 477], 3272493/10^8, 279530500/10^8⟩
theorem cell4575_ok : cell4575.linearCheck = true ∨ cell4575.check = true :=
  Or.inl (by decide +kernel)

def cell4576 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 72, 76], ![75, 81, 201, 435, 459], 3272493/10^8, 208963594/10^8⟩
theorem cell4576_ok : cell4576.linearCheck = true ∨ cell4576.check = true :=
  Or.inl (by decide +kernel)

def cell4577 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 72, 77], ![75, 81, 201, 435, 465], 3272493/10^8, 215431878/10^8⟩
theorem cell4577_ok : cell4577.linearCheck = true ∨ cell4577.check = true :=
  Or.inl (by decide +kernel)

def cell4578 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 73, 76], ![75, 81, 201, 441, 459], 3272493/10^8, 215470875/10^8⟩
theorem cell4578_ok : cell4578.linearCheck = true ∨ cell4578.check = true :=
  Or.inl (by decide +kernel)

def cell4579 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 73, 77], ![75, 81, 201, 441, 465], 3272493/10^8, 221935877/10^8⟩
theorem cell4579_ok : cell4579.linearCheck = true ∨ cell4579.check = true :=
  Or.inl (by decide +kernel)

def cell4580 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 74, 74], ![75, 81, 201, 447, 447], 3272493/10^8, 208954882/10^8⟩
theorem cell4580_ok : cell4580.linearCheck = true ∨ cell4580.check = true :=
  Or.inl (by decide +kernel)

def cell4581 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 74, 75], ![75, 81, 201, 447, 453], 3272493/10^8, 215495505/10^8⟩
theorem cell4581_ok : cell4581.linearCheck = true ∨ cell4581.check = true :=
  Or.inl (by decide +kernel)

def cell4582 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 74, 76], ![75, 81, 201, 447, 459], 3272493/10^8, 222009947/10^8⟩
theorem cell4582_ok : cell4582.linearCheck = true ∨ cell4582.check = true :=
  Or.inl (by decide +kernel)

def cell4583 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 74, 77], ![75, 81, 201, 447, 465], 3272493/10^8, 228473739/10^8⟩
theorem cell4583_ok : cell4583.linearCheck = true ∨ cell4583.check = true :=
  Or.inl (by decide +kernel)

def cell4584 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 75, 75], ![75, 81, 201, 453, 453], 3272493/10^8, 222036316/10^8⟩
theorem cell4584_ok : cell4584.linearCheck = true ∨ cell4584.check = true :=
  Or.inl (by decide +kernel)

def cell4585 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 75, 76], ![75, 81, 201, 453, 459], 3272493/10^8, 228551284/10^8⟩
theorem cell4585_ok : cell4585.linearCheck = true ∨ cell4585.check = true :=
  Or.inl (by decide +kernel)

def cell4586 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 77, 79], ![75, 81, 201, 465, 477], 3272493/10^8, 260713849/10^8⟩
theorem cell4586_ok : cell4586.linearCheck = true ∨ cell4586.check = true :=
  Or.inr (by decide +kernel)

def cell4587 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 78, 78], ![75, 81, 201, 471, 471], 3272493/10^8, 260813168/10^8⟩
theorem cell4587_ok : cell4587.linearCheck = true ∨ cell4587.check = true :=
  Or.inr (by decide +kernel)

def cell4588 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 78, 79], ![75, 81, 201, 471, 477], 3272493/10^8, 267129695/10^8⟩
theorem cell4588_ok : cell4588.linearCheck = true ∨ cell4588.check = true :=
  Or.inl (by decide +kernel)

def cell4589 : QuadraticCell :=
  ⟨96, ![12, 13, 33, 79, 79], ![75, 81, 201, 477, 477], 3272493/10^8, 273456912/10^8⟩
theorem cell4589_ok : cell4589.linearCheck = true ∨ cell4589.check = true :=
  Or.inl (by decide +kernel)

def cell4590 : QuadraticCell :=
  ⟨96, ![12, 13, 34, 74, 76], ![75, 81, 207, 447, 459], 3272493/10^8, 216245709/10^8⟩
theorem cell4590_ok : cell4590.linearCheck = true ∨ cell4590.check = true :=
  Or.inl (by decide +kernel)

def cell4591 : QuadraticCell :=
  ⟨96, ![12, 13, 34, 74, 77], ![75, 81, 207, 447, 465], 3272493/10^8, 222694727/10^8⟩
theorem cell4591_ok : cell4591.linearCheck = true ∨ cell4591.check = true :=
  Or.inl (by decide +kernel)

def cell4592 : QuadraticCell :=
  ⟨96, ![12, 13, 34, 75, 76], ![75, 81, 207, 453, 459], 3272493/10^8, 222783906/10^8⟩
theorem cell4592_ok : cell4592.linearCheck = true ∨ cell4592.check = true :=
  Or.inl (by decide +kernel)

def cell4593 : QuadraticCell :=
  ⟨96, ![12, 13, 34, 75, 77], ![75, 81, 207, 453, 465], 3272493/10^8, 229234190/10^8⟩
theorem cell4593_ok : cell4593.linearCheck = true ∨ cell4593.check = true :=
  Or.inr (by decide +kernel)

def cell4594 : QuadraticCell :=
  ⟨96, ![12, 13, 34, 76, 76], ![75, 81, 207, 459, 459], 3272493/10^8, 229291848/10^8⟩
theorem cell4594_ok : cell4594.linearCheck = true ∨ cell4594.check = true :=
  Or.inr (by decide +kernel)

def cell4595 : QuadraticCell :=
  ⟨96, ![12, 13, 34, 78, 79], ![75, 81, 207, 471, 477], 3272493/10^8, 261274734/10^8⟩
theorem cell4595_ok : cell4595.linearCheck = true ∨ cell4595.check = true :=
  Or.inr (by decide +kernel)

def cell4596 : QuadraticCell :=
  ⟨96, ![12, 13, 34, 79, 79], ![75, 81, 207, 477, 477], 3272493/10^8, 267583440/10^8⟩
theorem cell4596_ok : cell4596.linearCheck = true ∨ cell4596.check = true :=
  Or.inl (by decide +kernel)

def cell4597 : QuadraticCell :=
  ⟨96, ![12, 13, 35, 74, 76], ![75, 81, 213, 447, 459], 3272493/10^8, 210750407/10^8⟩
theorem cell4597_ok : cell4597.linearCheck = true ∨ cell4597.check = true :=
  Or.inl (by decide +kernel)

def cell4598 : QuadraticCell :=
  ⟨96, ![12, 13, 35, 74, 77], ![75, 81, 213, 447, 465], 3272493/10^8, 217180443/10^8⟩
theorem cell4598_ok : cell4598.linearCheck = true ∨ cell4598.check = true :=
  Or.inl (by decide +kernel)

def cell4599 : QuadraticCell :=
  ⟨96, ![12, 13, 35, 75, 76], ![75, 81, 213, 453, 459], 3272493/10^8, 217283287/10^8⟩
theorem cell4599_ok : cell4599.linearCheck = true ∨ cell4599.check = true :=
  Or.inl (by decide +kernel)

def cell4600 : QuadraticCell :=
  ⟨96, ![12, 13, 35, 75, 77], ![75, 81, 213, 453, 465], 3272493/10^8, 223715328/10^8⟩
theorem cell4600_ok : cell4600.linearCheck = true ∨ cell4600.check = true :=
  Or.inl (by decide +kernel)

def cell4601 : QuadraticCell :=
  ⟨96, ![12, 13, 35, 76, 76], ![75, 81, 213, 459, 459], 3272493/10^8, 223779576/10^8⟩
theorem cell4601_ok : cell4601.linearCheck = true ∨ cell4601.check = true :=
  Or.inl (by decide +kernel)

def cell4602 : QuadraticCell :=
  ⟨96, ![12, 13, 35, 76, 77], ![75, 81, 213, 459, 465], 3272493/10^8, 230215724/10^8⟩
theorem cell4602_ok : cell4602.linearCheck = true ∨ cell4602.check = true :=
  Or.inr (by decide +kernel)

def cell4603 : QuadraticCell :=
  ⟨96, ![12, 13, 35, 79, 79], ![75, 81, 213, 477, 477], 3272493/10^8, 261949521/10^8⟩
theorem cell4603_ok : cell4603.linearCheck = true ∨ cell4603.check = true :=
  Or.inl (by decide +kernel)

def cell4604 : QuadraticCell :=
  ⟨96, ![12, 13, 36, 76, 76], ![75, 81, 219, 459, 459], 3272493/10^8, 218575463/10^8⟩
theorem cell4604_ok : cell4604.linearCheck = true ∨ cell4604.check = true :=
  Or.inl (by decide +kernel)

def cell4605 : QuadraticCell :=
  ⟨96, ![12, 13, 36, 76, 77], ![75, 81, 219, 459, 465], 3272493/10^8, 224989784/10^8⟩
theorem cell4605_ok : cell4605.linearCheck = true ∨ cell4605.check = true :=
  Or.inl (by decide +kernel)

def cell4606 : QuadraticCell :=
  ⟨96, ![12, 13, 37, 76, 76], ![75, 81, 225, 459, 459], 3272493/10^8, 213725085/10^8⟩
theorem cell4606_ok : cell4606.linearCheck = true ∨ cell4606.check = true :=
  Or.inl (by decide +kernel)

def cell4607 : QuadraticCell :=
  ⟨96, ![12, 13, 37, 76, 77], ![75, 81, 225, 459, 465], 3272493/10^8, 220112273/10^8⟩
theorem cell4607_ok : cell4607.linearCheck = true ∨ cell4607.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell4224, cell4225, cell4226, cell4227, cell4228, cell4229, cell4230, cell4231, cell4232, cell4233, cell4234, cell4235]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4224_ok
  · exact cell4225_ok
  · exact cell4226_ok
  · exact cell4227_ok
  · exact cell4228_ok
  · exact cell4229_ok
  · exact cell4230_ok
  · exact cell4231_ok
  · exact cell4232_ok
  · exact cell4233_ok
  · exact cell4234_ok
  · exact cell4235_ok

def part1 : List QuadraticCell := [cell4236, cell4237, cell4238, cell4239, cell4240, cell4241, cell4242, cell4243, cell4244, cell4245, cell4246, cell4247]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4236_ok
  · exact cell4237_ok
  · exact cell4238_ok
  · exact cell4239_ok
  · exact cell4240_ok
  · exact cell4241_ok
  · exact cell4242_ok
  · exact cell4243_ok
  · exact cell4244_ok
  · exact cell4245_ok
  · exact cell4246_ok
  · exact cell4247_ok

def part2 : List QuadraticCell := [cell4248, cell4249, cell4250, cell4251, cell4252, cell4253, cell4254, cell4255, cell4256, cell4257, cell4258, cell4259]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4248_ok
  · exact cell4249_ok
  · exact cell4250_ok
  · exact cell4251_ok
  · exact cell4252_ok
  · exact cell4253_ok
  · exact cell4254_ok
  · exact cell4255_ok
  · exact cell4256_ok
  · exact cell4257_ok
  · exact cell4258_ok
  · exact cell4259_ok

def part3 : List QuadraticCell := [cell4260, cell4261, cell4262, cell4263, cell4264, cell4265, cell4266, cell4267, cell4268, cell4269, cell4270, cell4271]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4260_ok
  · exact cell4261_ok
  · exact cell4262_ok
  · exact cell4263_ok
  · exact cell4264_ok
  · exact cell4265_ok
  · exact cell4266_ok
  · exact cell4267_ok
  · exact cell4268_ok
  · exact cell4269_ok
  · exact cell4270_ok
  · exact cell4271_ok

def part4 : List QuadraticCell := [cell4272, cell4273, cell4274, cell4275, cell4276, cell4277, cell4278, cell4279, cell4280, cell4281, cell4282, cell4283]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4272_ok
  · exact cell4273_ok
  · exact cell4274_ok
  · exact cell4275_ok
  · exact cell4276_ok
  · exact cell4277_ok
  · exact cell4278_ok
  · exact cell4279_ok
  · exact cell4280_ok
  · exact cell4281_ok
  · exact cell4282_ok
  · exact cell4283_ok

def part5 : List QuadraticCell := [cell4284, cell4285, cell4286, cell4287, cell4288, cell4289, cell4290, cell4291, cell4292, cell4293, cell4294, cell4295]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4284_ok
  · exact cell4285_ok
  · exact cell4286_ok
  · exact cell4287_ok
  · exact cell4288_ok
  · exact cell4289_ok
  · exact cell4290_ok
  · exact cell4291_ok
  · exact cell4292_ok
  · exact cell4293_ok
  · exact cell4294_ok
  · exact cell4295_ok

def part6 : List QuadraticCell := [cell4296, cell4297, cell4298, cell4299, cell4300, cell4301, cell4302, cell4303, cell4304, cell4305, cell4306, cell4307]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4296_ok
  · exact cell4297_ok
  · exact cell4298_ok
  · exact cell4299_ok
  · exact cell4300_ok
  · exact cell4301_ok
  · exact cell4302_ok
  · exact cell4303_ok
  · exact cell4304_ok
  · exact cell4305_ok
  · exact cell4306_ok
  · exact cell4307_ok

def part7 : List QuadraticCell := [cell4308, cell4309, cell4310, cell4311, cell4312, cell4313, cell4314, cell4315, cell4316, cell4317, cell4318, cell4319]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4308_ok
  · exact cell4309_ok
  · exact cell4310_ok
  · exact cell4311_ok
  · exact cell4312_ok
  · exact cell4313_ok
  · exact cell4314_ok
  · exact cell4315_ok
  · exact cell4316_ok
  · exact cell4317_ok
  · exact cell4318_ok
  · exact cell4319_ok

def part8 : List QuadraticCell := [cell4320, cell4321, cell4322, cell4323, cell4324, cell4325, cell4326, cell4327, cell4328, cell4329, cell4330, cell4331]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4320_ok
  · exact cell4321_ok
  · exact cell4322_ok
  · exact cell4323_ok
  · exact cell4324_ok
  · exact cell4325_ok
  · exact cell4326_ok
  · exact cell4327_ok
  · exact cell4328_ok
  · exact cell4329_ok
  · exact cell4330_ok
  · exact cell4331_ok

def part9 : List QuadraticCell := [cell4332, cell4333, cell4334, cell4335, cell4336, cell4337, cell4338, cell4339, cell4340, cell4341, cell4342, cell4343]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4332_ok
  · exact cell4333_ok
  · exact cell4334_ok
  · exact cell4335_ok
  · exact cell4336_ok
  · exact cell4337_ok
  · exact cell4338_ok
  · exact cell4339_ok
  · exact cell4340_ok
  · exact cell4341_ok
  · exact cell4342_ok
  · exact cell4343_ok

def part10 : List QuadraticCell := [cell4344, cell4345, cell4346, cell4347, cell4348, cell4349, cell4350, cell4351, cell4352, cell4353, cell4354, cell4355]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4344_ok
  · exact cell4345_ok
  · exact cell4346_ok
  · exact cell4347_ok
  · exact cell4348_ok
  · exact cell4349_ok
  · exact cell4350_ok
  · exact cell4351_ok
  · exact cell4352_ok
  · exact cell4353_ok
  · exact cell4354_ok
  · exact cell4355_ok

def part11 : List QuadraticCell := [cell4356, cell4357, cell4358, cell4359, cell4360, cell4361, cell4362, cell4363, cell4364, cell4365, cell4366, cell4367]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4356_ok
  · exact cell4357_ok
  · exact cell4358_ok
  · exact cell4359_ok
  · exact cell4360_ok
  · exact cell4361_ok
  · exact cell4362_ok
  · exact cell4363_ok
  · exact cell4364_ok
  · exact cell4365_ok
  · exact cell4366_ok
  · exact cell4367_ok

def part12 : List QuadraticCell := [cell4368, cell4369, cell4370, cell4371, cell4372, cell4373, cell4374, cell4375, cell4376, cell4377, cell4378, cell4379]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4368_ok
  · exact cell4369_ok
  · exact cell4370_ok
  · exact cell4371_ok
  · exact cell4372_ok
  · exact cell4373_ok
  · exact cell4374_ok
  · exact cell4375_ok
  · exact cell4376_ok
  · exact cell4377_ok
  · exact cell4378_ok
  · exact cell4379_ok

def part13 : List QuadraticCell := [cell4380, cell4381, cell4382, cell4383, cell4384, cell4385, cell4386, cell4387, cell4388, cell4389, cell4390, cell4391]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4380_ok
  · exact cell4381_ok
  · exact cell4382_ok
  · exact cell4383_ok
  · exact cell4384_ok
  · exact cell4385_ok
  · exact cell4386_ok
  · exact cell4387_ok
  · exact cell4388_ok
  · exact cell4389_ok
  · exact cell4390_ok
  · exact cell4391_ok

def part14 : List QuadraticCell := [cell4392, cell4393, cell4394, cell4395, cell4396, cell4397, cell4398, cell4399, cell4400, cell4401, cell4402, cell4403]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4392_ok
  · exact cell4393_ok
  · exact cell4394_ok
  · exact cell4395_ok
  · exact cell4396_ok
  · exact cell4397_ok
  · exact cell4398_ok
  · exact cell4399_ok
  · exact cell4400_ok
  · exact cell4401_ok
  · exact cell4402_ok
  · exact cell4403_ok

def part15 : List QuadraticCell := [cell4404, cell4405, cell4406, cell4407, cell4408, cell4409, cell4410, cell4411, cell4412, cell4413, cell4414, cell4415]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4404_ok
  · exact cell4405_ok
  · exact cell4406_ok
  · exact cell4407_ok
  · exact cell4408_ok
  · exact cell4409_ok
  · exact cell4410_ok
  · exact cell4411_ok
  · exact cell4412_ok
  · exact cell4413_ok
  · exact cell4414_ok
  · exact cell4415_ok

def part16 : List QuadraticCell := [cell4416, cell4417, cell4418, cell4419, cell4420, cell4421, cell4422, cell4423, cell4424, cell4425, cell4426, cell4427]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4416_ok
  · exact cell4417_ok
  · exact cell4418_ok
  · exact cell4419_ok
  · exact cell4420_ok
  · exact cell4421_ok
  · exact cell4422_ok
  · exact cell4423_ok
  · exact cell4424_ok
  · exact cell4425_ok
  · exact cell4426_ok
  · exact cell4427_ok

def part17 : List QuadraticCell := [cell4428, cell4429, cell4430, cell4431, cell4432, cell4433, cell4434, cell4435, cell4436, cell4437, cell4438, cell4439]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4428_ok
  · exact cell4429_ok
  · exact cell4430_ok
  · exact cell4431_ok
  · exact cell4432_ok
  · exact cell4433_ok
  · exact cell4434_ok
  · exact cell4435_ok
  · exact cell4436_ok
  · exact cell4437_ok
  · exact cell4438_ok
  · exact cell4439_ok

def part18 : List QuadraticCell := [cell4440, cell4441, cell4442, cell4443, cell4444, cell4445, cell4446, cell4447, cell4448, cell4449, cell4450, cell4451]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4440_ok
  · exact cell4441_ok
  · exact cell4442_ok
  · exact cell4443_ok
  · exact cell4444_ok
  · exact cell4445_ok
  · exact cell4446_ok
  · exact cell4447_ok
  · exact cell4448_ok
  · exact cell4449_ok
  · exact cell4450_ok
  · exact cell4451_ok

def part19 : List QuadraticCell := [cell4452, cell4453, cell4454, cell4455, cell4456, cell4457, cell4458, cell4459, cell4460, cell4461, cell4462, cell4463]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4452_ok
  · exact cell4453_ok
  · exact cell4454_ok
  · exact cell4455_ok
  · exact cell4456_ok
  · exact cell4457_ok
  · exact cell4458_ok
  · exact cell4459_ok
  · exact cell4460_ok
  · exact cell4461_ok
  · exact cell4462_ok
  · exact cell4463_ok

def part20 : List QuadraticCell := [cell4464, cell4465, cell4466, cell4467, cell4468, cell4469, cell4470, cell4471, cell4472, cell4473, cell4474, cell4475]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4464_ok
  · exact cell4465_ok
  · exact cell4466_ok
  · exact cell4467_ok
  · exact cell4468_ok
  · exact cell4469_ok
  · exact cell4470_ok
  · exact cell4471_ok
  · exact cell4472_ok
  · exact cell4473_ok
  · exact cell4474_ok
  · exact cell4475_ok

def part21 : List QuadraticCell := [cell4476, cell4477, cell4478, cell4479, cell4480, cell4481, cell4482, cell4483, cell4484, cell4485, cell4486, cell4487]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4476_ok
  · exact cell4477_ok
  · exact cell4478_ok
  · exact cell4479_ok
  · exact cell4480_ok
  · exact cell4481_ok
  · exact cell4482_ok
  · exact cell4483_ok
  · exact cell4484_ok
  · exact cell4485_ok
  · exact cell4486_ok
  · exact cell4487_ok

def part22 : List QuadraticCell := [cell4488, cell4489, cell4490, cell4491, cell4492, cell4493, cell4494, cell4495, cell4496, cell4497, cell4498, cell4499]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4488_ok
  · exact cell4489_ok
  · exact cell4490_ok
  · exact cell4491_ok
  · exact cell4492_ok
  · exact cell4493_ok
  · exact cell4494_ok
  · exact cell4495_ok
  · exact cell4496_ok
  · exact cell4497_ok
  · exact cell4498_ok
  · exact cell4499_ok

def part23 : List QuadraticCell := [cell4500, cell4501, cell4502, cell4503, cell4504, cell4505, cell4506, cell4507, cell4508, cell4509, cell4510, cell4511]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4500_ok
  · exact cell4501_ok
  · exact cell4502_ok
  · exact cell4503_ok
  · exact cell4504_ok
  · exact cell4505_ok
  · exact cell4506_ok
  · exact cell4507_ok
  · exact cell4508_ok
  · exact cell4509_ok
  · exact cell4510_ok
  · exact cell4511_ok

def part24 : List QuadraticCell := [cell4512, cell4513, cell4514, cell4515, cell4516, cell4517, cell4518, cell4519, cell4520, cell4521, cell4522, cell4523]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4512_ok
  · exact cell4513_ok
  · exact cell4514_ok
  · exact cell4515_ok
  · exact cell4516_ok
  · exact cell4517_ok
  · exact cell4518_ok
  · exact cell4519_ok
  · exact cell4520_ok
  · exact cell4521_ok
  · exact cell4522_ok
  · exact cell4523_ok

def part25 : List QuadraticCell := [cell4524, cell4525, cell4526, cell4527, cell4528, cell4529, cell4530, cell4531, cell4532, cell4533, cell4534, cell4535]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4524_ok
  · exact cell4525_ok
  · exact cell4526_ok
  · exact cell4527_ok
  · exact cell4528_ok
  · exact cell4529_ok
  · exact cell4530_ok
  · exact cell4531_ok
  · exact cell4532_ok
  · exact cell4533_ok
  · exact cell4534_ok
  · exact cell4535_ok

def part26 : List QuadraticCell := [cell4536, cell4537, cell4538, cell4539, cell4540, cell4541, cell4542, cell4543, cell4544, cell4545, cell4546, cell4547]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4536_ok
  · exact cell4537_ok
  · exact cell4538_ok
  · exact cell4539_ok
  · exact cell4540_ok
  · exact cell4541_ok
  · exact cell4542_ok
  · exact cell4543_ok
  · exact cell4544_ok
  · exact cell4545_ok
  · exact cell4546_ok
  · exact cell4547_ok

def part27 : List QuadraticCell := [cell4548, cell4549, cell4550, cell4551, cell4552, cell4553, cell4554, cell4555, cell4556, cell4557, cell4558, cell4559]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4548_ok
  · exact cell4549_ok
  · exact cell4550_ok
  · exact cell4551_ok
  · exact cell4552_ok
  · exact cell4553_ok
  · exact cell4554_ok
  · exact cell4555_ok
  · exact cell4556_ok
  · exact cell4557_ok
  · exact cell4558_ok
  · exact cell4559_ok

def part28 : List QuadraticCell := [cell4560, cell4561, cell4562, cell4563, cell4564, cell4565, cell4566, cell4567, cell4568, cell4569, cell4570, cell4571]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4560_ok
  · exact cell4561_ok
  · exact cell4562_ok
  · exact cell4563_ok
  · exact cell4564_ok
  · exact cell4565_ok
  · exact cell4566_ok
  · exact cell4567_ok
  · exact cell4568_ok
  · exact cell4569_ok
  · exact cell4570_ok
  · exact cell4571_ok

def part29 : List QuadraticCell := [cell4572, cell4573, cell4574, cell4575, cell4576, cell4577, cell4578, cell4579, cell4580, cell4581, cell4582, cell4583]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4572_ok
  · exact cell4573_ok
  · exact cell4574_ok
  · exact cell4575_ok
  · exact cell4576_ok
  · exact cell4577_ok
  · exact cell4578_ok
  · exact cell4579_ok
  · exact cell4580_ok
  · exact cell4581_ok
  · exact cell4582_ok
  · exact cell4583_ok

def part30 : List QuadraticCell := [cell4584, cell4585, cell4586, cell4587, cell4588, cell4589, cell4590, cell4591, cell4592, cell4593, cell4594, cell4595]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4584_ok
  · exact cell4585_ok
  · exact cell4586_ok
  · exact cell4587_ok
  · exact cell4588_ok
  · exact cell4589_ok
  · exact cell4590_ok
  · exact cell4591_ok
  · exact cell4592_ok
  · exact cell4593_ok
  · exact cell4594_ok
  · exact cell4595_ok

def part31 : List QuadraticCell := [cell4596, cell4597, cell4598, cell4599, cell4600, cell4601, cell4602, cell4603, cell4604, cell4605, cell4606, cell4607]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell4596_ok
  · exact cell4597_ok
  · exact cell4598_ok
  · exact cell4599_ok
  · exact cell4600_ok
  · exact cell4601_ok
  · exact cell4602_ok
  · exact cell4603_ok
  · exact cell4604_ok
  · exact cell4605_ok
  · exact cell4606_ok
  · exact cell4607_ok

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
end Profiles96_4224_4608
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles96_4224_4608.all_physical
