import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row381

private def orth (j : Nat) : Nat := (if j < 190 then (if j < 67 then (if j < 25 then (if j < 16 then (if j = 14 then 0xdf3b638cdbf61634e7cd46917ffcf24cfab else 0) else (if j = 16 then 0x78bfc38be226d5f77f63403a74bd6431bff else 0)) else (if j < 43 then (if j = 25 then 0xdef89fa477ec1be500f2e9945ffc7257547 else 0) else (if j < 58 then (if j = 43 then 0x74bff437a5331806b75649f995b93e41f8c else 0) else (if j = 58 then 0xd3f6f3d913f95645934b4d95ccb92a45fff else 0)))) else (if j < 150 then (if j < 109 then (if j = 67 then 0x908014495bead39ea90651d03db8e6f3197 else 0) else (if j < 117 then (if j = 109 then 0x747ff3abc81fd6775394487e64f8f2467b0 else 0) else (if j = 117 then 0x803ff595183efc25178137d886f78934f80 else 0))) else (if j < 163 then (if j = 150 then 0xf4f1affcccf257c57c92f910df98c238d84 else 0) else (if j < 169 then (if j = 163 then 0xd572ddfcebd2209630badd931ffd244f4f8 else 0) else (if j = 169 then 0xe1bbd350e9f753753be05712affcf135bb4 else 0))))) else (if j < 287 then (if j < 231 then (if j < 200 then (if j = 190 then 0x7cbff3c3ef2b1835cf8043b94711262c3c5 else 0) else (if j < 204 then (if j = 200 then 0x797ff7a51234b92507614659f3e7993dbc0 else 0) else (if j = 204 then 0xe2f9f31cfffcd3d5aba044911e254743bff else 0))) else (if j < 235 then (if j = 231 then 0xf23772c912facfe583f3584e6ffd382d7cd else 0) else (if j < 245 then (if j = 235 then 0xcc7cb494a2ffd7f48b9938d71e64cf53ff4 else 0) else (if j = 245 then 0xe9f10ffce6e0d804e4dfe5cfbf9c846197d else 0)))) else (if j < 333 then (if j < 289 then (if j = 287 then 0xe9f96f00d1ec9d85648dffd10fed2a39ce5 else 0) else (if j < 325 then (if j = 289 then 0x803f52cfca381688033a4bb6648daf26bff else 0) else (if j = 325 then 0x807ff2f386309798bf534eb9639d40463f2 else 0))) else (if j < 336 then (if j = 333 then 0xe8b2df38e8ebe054fc57ffcf8f99553d4d9 else 0) else (if j < 384 then (if j = 336 then 0xedb7bffcd3e995f540daf1d0df309552d80 else 0) else (if j = 384 then 0xc5fbb5188ae9d80507c83e95cffce75af59 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 258 then (if j < 163 then (if j < 58 then (if j < 16 then (if j = 14 then 0x8000197e6575dfb7e571a7292701cf6ed87 else 0) else (if j = 16 then 0x80001875cc9ddd9779eaa421494dc57ad59 else 0)) else (if j < 67 then (if j = 58 then 0x80001806695162888a08a26897adc47895d else 0) else (if j < 109 then (if j = 67 then 0x8000186e347223475ddd9faa679dda5b5ae else 0) else (if j = 109 then 0x800017763093a476adb4a7606951e26d571 else 0)))) else (if j < 235 then (if j < 169 then (if j = 163 then 0x8000177dcf8899a7c6a5856946b5b777617 else 0) else (if j < 204 then (if j = 169 then 0x800017d6297363c9a5719b287709d07c58a else 0) else (if j = 204 then 0x80001966bb591a7861c9a7eb1765a773562 else 0))) else (if j < 245 then (if j = 235 then 0x8000199a0e6065d70deca9a63765ef6d17a else 0) else (if j < 250 then (if j = 245 then 0x800016967d70e227761c8427d70219735cc else 0) else (if j = 250 then 0x80001a122456e4b755dc9f66f77a0b5a1c3 else 0))))) else (if j < 382 then (if j < 299 then (if j < 287 then (if j = 258 then 0x800019ade6a3d2d8b5c7a56448f1867d171 else 0) else (if j = 287 then 0x8000182e195c18299e847f6aa6dd9f7ca11 else 0)) else (if j < 325 then (if j = 299 then 0x800019f52d7ea4cac55f95dda7d20196580 else 0) else (if j < 336 then (if j = 325 then 0x8000170dd7af6286ddcaa52069fdd67194b else 0) else (if j = 336 then 0x80001686854b22c976257ca806fe0b7b9d6 else 0)))) else (if j < 391 then (if j < 384 then (if j = 382 then 0x800017d61296df150e6b98667881745ce31 else 0) else (if j < 388 then (if j = 384 then 0x80001a42017a23773d81aba6b6d9f168d9c else 0) else (if j = 388 then 0x80001972f3572a93c5ba9beca7bdeb5e573 else 0))) else (if j < 402 then (if j = 391 then 0x803ff611ff1ae638f373899b437eac277fe else 0) else (if j < 404 then (if j = 402 then 0x803ff74ddc70ccd873a53d2cf61d1094356 else 0) else (if j = 404 then 0x803f13ffff50d60a09dd8cbba9453c5f509 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 381 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 381 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 381 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 381 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 381 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 381 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 381 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 381 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 381 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 381 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 381 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 381 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 381 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 381 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 381 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 381 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 381 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 381 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 381 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 381 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 381 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 381 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 381 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 381 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 381 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 381 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 381. -/
theorem checked : Rows 381 382 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row381

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
