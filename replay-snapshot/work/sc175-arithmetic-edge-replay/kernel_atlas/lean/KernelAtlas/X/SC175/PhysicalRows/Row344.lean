import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row344

private def orth (j : Nat) : Nat := (if j < 151 then (if j < 80 then (if j < 7 then (if j < 6 then (if j = 4 then 0x8bc0156d2fe652439bd436131e9d394efdc else 0) else (if j = 6 then 0x60401e196adc5d64ec8eee4d0ec9435a917 else 0)) else (if j < 46 then (if j = 7 then 0x86401628fc557c325fca059b460f7665fa6 else 0) else (if j < 72 then (if j = 46 then 0xb282995d20423722737235dab22f8e59bff else 0) else (if j = 72 then 0x25f5e6a937d5d1dffcac4a4deeb4d8dfdf4 else 0)))) else (if j < 104 then (if j < 94 then (if j = 80 then 0x7380153558d11213ebfc44d0df894a57b57 else 0) else (if j < 100 then (if j = 94 then 0x1b6fa6a1a1d451cf687141d27ffcdae4168 else 0) else (if j = 100 then 0x89c0162d06d916a2e3e82ed80f08ee62b8a else 0))) else (if j < 111 then (if j = 104 then 0xd341645abe0496fd4b84c0aeffd17e497b else 0) else (if j < 141 then (if j = 111 then 0x7a02055d4ccc55b377f446d3cffd0361b22 else 0) else (if j = 141 then 0xaa425851572976b3bb975610f2c3bb4bfff else 0))))) else (if j < 236 then (if j < 197 then (if j < 178 then (if j = 151 then 0xdb615f9b5dfcf6fbc693ad27f90c7ffd43 else 0) else (if j < 184 then (if j = 178 then 0x9840167d13383d836fbb21962567ba46bea else 0) else (if j = 184 then 0xf03743b7f542910417ff39bd46cd112f7c6 else 0))) else (if j < 203 then (if j = 197 then 0xf435239fcb42d085f3be3fba245d76353ff else 0) else (if j < 211 then (if j = 203 then 0x980015212ade5363ffe143951f310a4f78e else 0) else (if j = 211 then 0xdcfcd543f347521243ef2bfff871013af4b else 0)))) else (if j < 268 then (if j < 265 then (if j = 236 then 0x7ec015a14f43399367cc2f10967fa758396 else 0) else (if j < 267 then (if j = 265 then 0x770015e12bd9543357e03194bee92c5f78d else 0) else (if j = 267 then 0xa283b755494878f2fb741fdb04e339587ff else 0))) else (if j < 354 then (if j = 268 then 0x182de64df7c90f3ec0af57517ffcf5df51c else 0) else (if j < 359 then (if j = 354 then 0xacc5f8615137b7637367401753cb624e3ff else 0) else (if j = 359 then 0x1af8969d40e8521ffc5827929f20c9f55d4 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 355 then (if j < 184 then (if j < 100 then (if j < 94 then (if j = 80 then 0x800018a27174dd59855e5ea5e4fe3da6612 else 0) else (if j = 94 then 0x800017cd8f8520677a865ea40496698c288 else 0)) else (if j < 111 then (if j = 100 then 0x800018f5c574e6b8bd916222b53668a1e11 else 0) else (if j < 141 then (if j = 111 then 0x800018260e89e339c91c5ce494a660a5227 else 0) else (if j = 141 then 0x8000147643a7a40739f344e5c821d2b31ea else 0)))) else (if j < 236 then (if j < 203 then (if j = 184 then 0x8000183dae83a338c9d05d1f55ea3db121c else 0) else (if j = 203 then 0x800016b9f471262a85975d23651a60a9e09 else 0)) else (if j < 267 then (if j = 236 then 0x800017d68476ddf9497c62a6e665c2a7210 else 0) else (if j < 321 then (if j = 267 then 0x800018c5f19a544905f06f64073dd4a21d9 else 0) else (if j = 321 then 0x800018ea6c78150a359c7c656679c09bdeb else 0))))) else (if j < 389 then (if j < 373 then (if j < 364 then (if j = 355 then 0x803ff8661828a268e6ce8e5e1a95976b9fb else 0) else (if j = 364 then 0x800018c58d85e4fa793f6a1c96363caee0b else 0)) else (if j < 374 then (if j = 373 then 0x803ffaa2a27cd2de0813939ab769adeb0d4 else 0) else (if j < 386 then (if j = 374 then 0x803ffd9c9296e205024b9010c7f28a4c2fe else 0) else (if j = 386 then 0x803ff74e587cdee7ca033bdd17d5edcca2c else 0)))) else (if j < 400 then (if j < 391 then (if j = 389 then 0x80001815347e1e8816e25f98a8da4898a17 else 0) else (if j < 398 then (if j = 391 then 0x803ff97e052c27644f6329ac53298f8fffd else 0) else (if j = 398 then 0x803e985df063d77ffcf33edd54aa1eee62f else 0))) else (if j < 402 then (if j = 400 then 0x803d16be005edab74b5a302c72f5818efff else 0) else (if j < 406 then (if j = 402 then 0x803ff22674788bbb43968cd5b4c6ad3d79f else 0) else (if j = 406 then 0x803ff9327b83895c5d8010eca76170b2ee0 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 344 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 344 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 344 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 344 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 344 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 344 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 344 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 344 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 344 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 344 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 344 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 344 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 344 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 344 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 344 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 344 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 344 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 344 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 344 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 344 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 344 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 344 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 344 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 344 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 344 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 344 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 344. -/
theorem checked : Rows 344 345 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row344

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
