import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row242

private def orth (j : Nat) : Nat := (if j < 189 then (if j < 126 then (if j < 60 then (if j < 33 then (if j < 30 then (if j = 29 then 0xb840144ffb483b2229979ef863578d284fb else 0) else (if j = 30 then 0xe4bbc44111663ff35f716216419be74eb8d else 0)) else (if j < 42 then (if j = 33 then 0xbebe2e38b4687ff27581fe1c1323995d073 else 0) else (if j = 42 then 0xb1839383ff443ad44d51777812abfc2d946 else 0))) else (if j < 103 then (if j < 96 then (if j = 60 then 0xd5ff1364d4a1fe030b2a1a94e463e0547ff else 0) else (if j = 96 then 0xeab622491078bca4d77d449523bbff387cd else 0)) else (if j < 125 then (if j = 103 then 0x82bffd1106724eff6d22ec0d25b21bc98d2 else 0) else (if j = 125 then 0xd9b8c358e4993b7363542f584353ff4dfb5 else 0)))) else (if j < 134 then (if j < 131 then (if j < 130 then (if j = 126 then 0xd7f85da905543ff48521f7d3633fa04f93e else 0) else (if j = 130 then 0xcbbbbf20f0547f424172f2953257ff5b8e0 else 0)) else (if j < 132 then (if j = 131 then 0x82ff2dbd01c909d5527affd35d6cda61911 else 0) else (if j = 132 then 0x8ec013afb047fb547574743bb3bf96440df else 0))) else (if j < 152 then (if j < 139 then (if j = 134 then 0xa00082b3ff5cbab2a1917ffb61efd3434f0 else 0) else (if j = 139 then 0x87bffe394ad8ca2575c6e3d0ce3586564fa else 0)) else (if j < 181 then (if j = 152 then 0x6efffec12e62c5bfd946ecd2b315c5fbca8 else 0) else (if j < 183 then (if j = 181 then 0x72bffd9cc7714bbf8d6fdd50d42e50e08a1 else 0) else (if j = 183 then 0xd0787ea90a53ba741152d795f313ff5093f else 0)))))) else (if j < 264 then (if j < 221 then (if j < 196 then (if j < 194 then (if j = 189 then 0x7fbffe092fc30e654e0ad3d60e554751d2d else 0) else (if j = 194 then 0x797efde14d5b0aeffd22fd4e15999de1ca0 else 0)) else (if j < 217 then (if j = 196 then 0x8a409257ec4e3b64e1595bbde287ff478f5 else 0) else (if j = 217 then 0xdcb82f20f947fff3953cfb93d3b7ec450e8 else 0))) else (if j < 253 then (if j < 240 then (if j = 221 then 0x823ffd8577684e2e9cfdee9024d9a7dacfd else 0) else (if j = 240 then 0xc3b9ad6cf65c7fc35d6cffd592ef62664f2 else 0)) else (if j < 254 then (if j = 253 then 0x87fffdf129bf0815528aefd3fed09f4b183 else 0) else (if j < 256 then (if j = 254 then 0xe4fb93a53765fff46333598ff3c79f503cb else 0) else (if j = 256 then 0x77bffda527698e8ef525d74f247226dfcf0 else 0))))) else (if j < 313 then (if j < 280 then (if j < 269 then (if j = 264 then 0xc2c3b487ff377ba3ad5d8cb5b39fc51e14f else 0) else (if j = 269 then 0x9a8023cbc43a3a45516a607843afff37535 else 0)) else (if j < 296 then (if j = 280 then 0xbb42f42bff50f99355458af9424b9b2a96a else 0) else (if j = 296 then 0xcc7a8f44bc5fbc53455ee61a130bff4ccd3 else 0))) else (if j < 341 then (if j < 328 then (if j = 313 then 0xccf58d61354cfeb41151ffd2b497485710c else 0) else (if j = 328 then 0xc0b64d34fc5dbda3b57affd7b4a32c5bcc4 else 0)) else (if j < 349 then (if j = 341 then 0x7a3ffe7d845b09bf64fcf910e42166f20d8 else 0) else (if j < 361 then (if j = 349 then 0x7a7ffe393c60cb7fb90eeecb652219dc4bd else 0) else (if j = 361 then 0xdf36b2291c813c3537453790d5cf9f413ff else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 396 then (if j < 361 then (if j = 341 then 0x80001825c6776ca88d6765e656c25a7ea00 else 0) else (if j < 393 then (if j = 361 then 0x800018e693471798aa769467d615d2a1956 else 0) else (if j = 393 then 0x803fa8fbb8542de2f51f88fff5f14587900 else 0))) else (if j < 406 then (if j = 396 then 0x800017de1e9221293d416327856a8096dc8 else 0) else (if j < 407 then (if j = 406 then 0x803a09a1b8bbc01c41df732ac6def665146 else 0) else (if j = 407 then 0x8000156a8680295b34be5f67f546859b1c3 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 242 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 242 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 242 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 242 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 242 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 242 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 242 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 242 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 242 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 242 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 242 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 242 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 242 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 242 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 242 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 242 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 242 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 242 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 242 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 242 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 242 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 242 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 242 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 242 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 242 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 242 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 242. -/
theorem checked : Rows 242 243 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row242

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
