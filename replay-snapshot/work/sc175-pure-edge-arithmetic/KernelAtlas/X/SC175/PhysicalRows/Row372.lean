import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row372

private def orth (j : Nat) : Nat := (if j < 217 then (if j < 131 then (if j < 79 then (if j = 33 then 0x747ad5b95b45fd839b622b177533574efff else 0) else (if j < 130 then (if j = 79 then 0x2a79f4498bd71103e3ff54909e8130483b6 else 0) else (if j = 130 then 0x78bff5a54a3d7e9283cf2f8f94ebd0547ef else 0))) else (if j < 183 then (if j < 139 then (if j = 131 then 0x297784cd5fd451741fff40d1cf1d2f57b8e else 0) else (if j = 139 then 0x393a83f5a1d5cd64d7ff534c9f65664838b else 0)) else (if j < 189 then (if j = 183 then 0x7d3ff3b1713c7ed40fc23a0da617c049bd4 else 0) else (if j = 189 then 0x33b903bda4d74e34bbff5d8e0f2d4e3c3a3 else 0)))) else (if j < 253 then (if j < 218 then (if j = 217 then 0x81be93d13e4d3ff33bcc1d50d763bf507a7 else 0) else (if j < 240 then (if j = 218 then 0x80bff42f314011c82f9d55b9d25d63513cf else 0) else (if j = 240 then 0x74fff54d4f483f027fae239434fb96597f6 else 0))) else (if j < 296 then (if j < 272 then (if j = 253 then 0x353594ad90c1121487ff5c10cf85384ff2b else 0) else (if j = 272 then 0x7cbff5375a3e912637c1487d940d3351f89 else 0)) else (if j < 369 then (if j = 296 then 0x83bed5913533bff3b3af31d3b4e3c1417ff else 0) else (if j = 369 then 0x2ff9b40d76ea4ed4b3c54ad05dfd5a3e3ff else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 264 then (if j < 120 then (if j < 42 then (if j < 23 then (if j = 18 then 0x80001a699168a5995584925323eab99da5b else 0) else (if j < 24 then (if j = 23 then 0x80001672407561e76658721e133ac087eab else 0) else (if j = 24 then 0x800019a1ab7ce738e54f951234a2c493a4f else 0))) else (if j < 79 then (if j = 42 then 0x80001899b76fe4d6d263931b22ced0692db else 0) else (if j < 86 then (if j = 79 then 0x800018d5d56c27c8dd938e9b03f6b48e22e else 0) else (if j = 86 then 0x800015722f6928483a3e6e5d234ed98c698 else 0)))) else (if j < 159 then (if j < 126 then (if j = 120 then 0x80001755f16b5fb886716e9f1326978b2c9 else 0) else (if j < 134 then (if j = 126 then 0x800018e24288d94971739f5d24562b8a648 else 0) else (if j = 134 then 0x80001775ea7f62e56ab38fdc522ac66c2fb else 0))) else (if j < 218 then (if j < 205 then (if j = 159 then 0x800019e52e83e23a09a68b143466a6a4241 else 0) else (if j = 205 then 0x800018657c8c234961b08ad4d51a9f99e3d else 0)) else (if j < 240 then (if j = 218 then 0x800017a6019ae32671de941606428b82a2b else 0) else (if j = 240 then 0x8000197a0c9856a851b6a61b44da3b84a30 else 0))))) else (if j < 330 then (if j < 284 then (if j < 269 then (if j = 264 then 0x800018e10c751e38a2dd94152292f06832b else 0) else (if j < 272 then (if j = 269 then 0x800019f57e58e4075e8c9a57c2d6de652f5 else 0) else (if j = 272 then 0x800018f2138225f6a1a29953e57aab84643 else 0))) else (if j < 311 then (if j < 308 then (if j = 284 then 0x8000171de2835b97c6a074df53028d886ca else 0) else (if j = 308 then 0x80001a313d76a67b4d238894950e8aab61b else 0)) else (if j < 328 then (if j = 311 then 0x800016e25664a39921e0705dd3d2b68e281 else 0) else (if j = 328 then 0x80001ad1e282146995b7b8db73ea397c242 else 0)))) else (if j < 364 then (if j < 332 then (if j = 330 then 0x803ff6f623a0951bb55f7668e3da5b55af2 else 0) else (if j < 333 then (if j = 332 then 0x8000153d49a925578a8e5655e7aa7f96a86 else 0) else (if j = 333 then 0x803e09117c68d7bf01624cd8626643ffe6c else 0))) else (if j < 380 then (if j < 374 then (if j = 364 then 0x803ff58209c41c9b00fd852172b26952f75 else 0) else (if j = 374 then 0x803ff9a54f689f36fef4979d187de15966b else 0)) else (if j < 385 then (if j = 380 then 0x800014fa7968e838b9f36de02512a88be2b else 0) else (if j = 385 then 0x803ff94a036f5524b3702a2713aded9eb95 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 372 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 372 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 372 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 372 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 372 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 372 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 372 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 372 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 372 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 372 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 372 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 372 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 372 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 372 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 372 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 372 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 372 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 372 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 372 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 372 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 372 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 372 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 372 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 372 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 372 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 372 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 372. -/
theorem checked : Rows 372 373 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row372

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
