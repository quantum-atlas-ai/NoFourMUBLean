import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row059
private def orth (j : Nat) : Nat := (if j < 236 then (if j < 104 then (if j < 72 then (if j < 70 then (if j = 62 then 0x82fff2559872f43503855f13e4cf6d43799 else 0) else (if j < 71 then (if j = 70 then 0xa7006fe90c3054cffceef28615c995f44fe else 0) else (if j = 71 then 0x94402ffcef4ad5df0cc7e4c8c42dc7ed15b else 0))) else (if j < 80 then (if j = 72 then 0x7efef1f3ba47f39705b056b5436bff44967 else 0) else (if j < 100 then (if j = 80 then 0xfb6f1ffd00fe948404bdf7903eddcd5005c else 0) else (if j = 100 then 0xe0f61f90ade7d3c38db2ffd5aeccef5b099 else 0)))) else (if j < 151 then (if j < 111 then (if j = 104 then 0x703ff2038657f2e705ac567b13bf875b512 else 0) else (if j < 141 then (if j = 111 then 0xeff31fd907ef1033cd51f4d14ffd054b0e9 else 0) else (if j = 141 then 0xc0f51ffd295cac25155fb515947bf25ad58 else 0))) else (if j < 178 then (if j < 172 then (if j = 151 then 0x82fff32b773f33372dc663f4649fa04654c else 0) else (if j = 172 then 0xbe02bffcf239984fe8abf8806635cfd895a else 0)) else (if j < 203 then (if j = 178 then 0xcf742ffd315530957d14d15675afcf44508 else 0) else (if j = 203 then 0xe1f73ffcc7e5d644452fe3980edd6a4bca1 else 0))))) else (if j < 288 then (if j < 267 then (if j < 261 then (if j = 236 then 0xd5316ffd66492e75892ec4d1359be04d95e else 0) else (if j < 265 then (if j = 261 then 0x927ff1c9d2533365ffbc751494df883175f else 0) else (if j = 265 then 0xebf01f7cdef4d4035d58ffd20e29815f059 else 0))) else (if j < 268 then (if j = 267 then 0xcdb9bffd0759b394893aecd5550795554cd else 0) else (if j < 271 then (if j = 268 then 0x7a7ff273945bf2b515f1853503bb614dd16 else 0) else (if j = 271 then 0x71bfd007df557736fd9942feb31bfe594e0 else 0)))) else (if j < 321 then (if j < 292 then (if j = 288 then 0x81001f751e4650ff2514f54f14a137f5d04 else 0) else (if j < 297 then (if j = 292 then 0xb6410f807844d91ffd05dc8295623ce852f else 0) else (if j = 297 then 0x73fff0fbeb5676f5ada35f39d277fe49d25 else 0))) else (if j < 353 then (if j < 322 then (if j = 321 then 0xd974effd644d2fd56d12d8d2663bb044927 else 0) else (if j = 322 then 0x9a001f391240570efcefde48a5c595e8556 else 0)) else (if j < 354 then (if j = 353 then 0xd2b66ffd225832e4992bd6d0944be757147 else 0) else (if j = 354 then 0xc0f76ffd125aaf24b566c5587497ea594f1 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 321 then (if j = 297 then 0x80001839bf9d1fe6ce0fa25a7999238fe06 else 0) else (if j = 321 then 0x8000164a896d96ea72268c640869259d1dc else 0)) else (if j < 403 then (if j = 386 then 0x803ff6a8e0bf1a2ba5ef9cf1070e116b4fc else 0) else (if j < 407 then (if j = 403 then 0x803ff72faab6c254726ecbae747db1b5445 else 0) else (if j = 407 then 0x803b47a692bcd91bfc019293868e34702e8 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 59 orth unbiased (59 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 13 (fun d => checkPair 59 orth unbiased (59 + (336 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 59 pass both released edge tests. -/
theorem checked : Rows 59 60 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window176
  · exact window192
  · exact window208
  · exact window224
  · exact window240
  · exact window256
  · exact window272
  · exact window288
  · exact window304
  · exact window320
  · exact window336
end Row059

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
