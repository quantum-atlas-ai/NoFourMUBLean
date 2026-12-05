import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row261

private def orth (j : Nat) : Nat := (if j < 200 then (if j < 109 then (if j < 43 then (if j < 16 then (if j < 14 then (if j = 2 then 0xa680166553d0905fbcdd500e0e290ae49ba else 0) else (if j = 14 then 0xd13ce54d28e49522dfe83ad20ffcf15ef88 else 0)) else (if j < 25 then (if j = 16 then 0x73fff4b3f3461214778b3638c7298035b7c else 0) else (if j = 25 then 0xd5fffe48bfe85f03b930e1957e40a76c539 else 0))) else (if j < 59 then (if j < 58 then (if j = 43 then 0x72bff5ffb95457b2e3453f36d90d6143ae5 else 0) else (if j = 58 then 0xce7a753d49ee9483738946950d09184fbff else 0)) else (if j < 67 then (if j = 59 then 0x6dfff751494df883175f1c9d2533365ffbc else 0) else (if j < 75 then (if j = 67 then 0x9d8335e18eda50dffc8449102ef8ebebd82 else 0) else (if j = 75 then 0x7a7ff60d603eb9045f7d37d506179053f6d else 0))))) else (if j < 160 then (if j < 124 then (if j < 117 then (if j = 109 then 0x70bff4f7d440549407a53dbd0771174672e else 0) else (if j = 117 then 0x76bf67dd282ebbd3a3822d5904438a48bff else 0)) else (if j < 150 then (if j = 124 then 0x7afff935512b75b3d7655b55019fad50fed else 0) else (if j = 150 then 0xef795ec541ee99b48c97ffcebe490b4ad4f else 0))) else (if j < 169 then (if j < 163 then (if j = 160 then 0x9541a6a5cacb4f3eb4c14e51cffd0cdd52b else 0) else (if j = 163 then 0xcfba7ccd20d4656524bbdb92affd4a6488e else 0)) else (if j < 190 then (if j = 169 then 0xd5bd251935e991f3afd54f94dffcc94b781 else 0) else (if j < 195 then (if j = 190 then 0x79fff52bf24e96527f8736364a194a3571f else 0) else (if j = 195 then 0x5a4019aa0019355ef0213290452b45e4612 else 0)))))) else (if j < 266 then (if j < 237 then (if j < 231 then (if j < 204 then (if j = 200 then 0x71bd39a93631f7239f404a9a71b37e51bff else 0) else (if j = 204 then 0xdcbd74dd3af3111347e1398f0ead3f507ff else 0)) else (if j < 235 then (if j = 231 then 0xdcb8247d68e54f1463db5a0f4ffd264536b else 0) else (if j = 235 then 0xc1ffb644d4f317b1fbd628181e58cc5ffff else 0))) else (if j < 247 then (if j < 245 then (if j = 237 then 0xb306068d0cce14cffcce55ceadfcdcd7607 else 0) else (if j = 245 then 0xf2fc2ffd2be7da6338c3f3cb1f38ae6fd45 else 0)) else (if j < 250 then (if j = 247 then 0x75fff8815e43f4729388415523838064bb7 else 0) else (if j < 258 then (if j = 250 then 0x90c016854cdad36f888f37d2ce18f7ee1bf else 0) else (if j = 258 then 0x6ffdf9915c44f43317253b9de2932a59fff else 0))))) else (if j < 325 then (if j < 274 then (if j < 273 then (if j = 266 then 0xb444c5a58dd1ceeffcd6624b8f64f1dad89 else 0) else (if j = 273 then 0x4b4b26f25b4d364d3c013a1276bb0ddddbf else 0)) else (if j < 289 then (if j = 274 then 0x4c04695daa0a78effc48304fe49b6eebdfe else 0) else (if j = 289 then 0x7c3ff3f7e8531165336d45345745be2b36c else 0))) else (if j < 366 then (if j < 348 then (if j = 325 then 0x7bfff45fa24a95556f6e4b7786155f4236f else 0) else (if j = 348 then 0x7abff7dd1c213b441baf4a92d437dd423b6 else 0)) else (if j < 371 then (if j = 366 then 0xca7ed5f0e7f211e337e926d33f211e537ff else 0) else (if j < 384 then (if j = 371 then 0x727ff54be633d2e4bf9d33fbd5294246fcd else 0) else (if j = 384 then 0xba3d7684c9dbd77313ec2b575ffce26ab53 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 333 then (if j = 231 then 0x8000163a907ddbab21696127158e1dae9d1 else 0) else (if j < 393 then (if j = 333 then 0x80001991a5749a18a25c592655c9f795a79 else 0) else (if j = 393 then 0x803e4bce37733ff3643257f1d0dafe7ae65 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 261 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 261 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 261 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 261 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 261 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 261 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 261 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 261 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 261 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 261 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 261 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 261 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 261 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 261 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 261 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 261 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 261 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 261 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 261 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 261 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 261 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 261 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 261 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 261 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 261 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 261 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 261. -/
theorem checked : Rows 261 262 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row261

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
