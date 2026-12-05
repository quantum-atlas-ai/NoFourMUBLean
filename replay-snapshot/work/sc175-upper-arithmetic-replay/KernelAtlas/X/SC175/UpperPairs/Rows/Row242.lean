import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row242
private def orth (j : Nat) : Nat := (if j < 296 then (if j < 264 then (if j < 254 then (if j = 253 then 0x87fffdf129bf0815528aefd3fed09f4b183 else 0) else (if j < 256 then (if j = 254 then 0xe4fb93a53765fff46333598ff3c79f503cb else 0) else (if j = 256 then 0x77bffda527698e8ef525d74f247226dfcf0 else 0))) else (if j < 269 then (if j = 264 then 0xc2c3b487ff377ba3ad5d8cb5b39fc51e14f else 0) else (if j < 280 then (if j = 269 then 0x9a8023cbc43a3a45516a607843afff37535 else 0) else (if j = 280 then 0xbb42f42bff50f99355458af9424b9b2a96a else 0)))) else (if j < 341 then (if j < 313 then (if j = 296 then 0xcc7a8f44bc5fbc53455ee61a130bff4ccd3 else 0) else (if j < 328 then (if j = 313 then 0xccf58d61354cfeb41151ffd2b497485710c else 0) else (if j = 328 then 0xc0b64d34fc5dbda3b57affd7b4a32c5bcc4 else 0))) else (if j < 349 then (if j = 341 then 0x7a3ffe7d845b09bf64fcf910e42166f20d8 else 0) else (if j < 361 then (if j = 349 then 0x7a7ffe393c60cb7fb90eeecb652219dc4bd else 0) else (if j = 361 then 0xdf36b2291c813c3537453790d5cf9f413ff else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 396 then (if j < 361 then (if j = 341 then 0x80001825c6776ca88d6765e656c25a7ea00 else 0) else (if j < 393 then (if j = 361 then 0x800018e693471798aa769467d615d2a1956 else 0) else (if j = 393 then 0x803fa8fbb8542de2f51f88fff5f14587900 else 0))) else (if j < 406 then (if j = 396 then 0x800017de1e9221293d416327856a8096dc8 else 0) else (if j < 407 then (if j = 406 then 0x803a09a1b8bbc01c41df732ac6def665146 else 0) else (if j = 407 then 0x8000156a8680295b34be5f67f546859b1c3 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 242 orth unbiased (242 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 242 orth unbiased (242 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 242 orth unbiased (242 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 242 orth unbiased (242 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 242 orth unbiased (242 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 242 orth unbiased (242 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 242 orth unbiased (242 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 242 orth unbiased (242 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 242 orth unbiased (242 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 242 orth unbiased (242 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 6 (fun d => checkPair 242 orth unbiased (242 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 242 pass both released edge tests. -/
theorem checked : Rows 242 243 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
end Row242

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
