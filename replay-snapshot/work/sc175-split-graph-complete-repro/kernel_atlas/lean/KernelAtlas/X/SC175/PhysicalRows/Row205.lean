import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row205

private def orth (j : Nat) : Nat := (if j < 146 then (if j < 73 then (if j < 48 then (if j < 15 then (if j = 3 then 0xbed95f90fffd01edcbb47613e1cffe58b3 else 0) else (if j < 28 then (if j = 15 then 0x7ec01c3965559b2f0cc2d0155554f2de9aa else 0) else (if j = 28 then 0xff4a5ed08ffc7dfe5083a5d6e453ef908f else 0))) else (if j < 52 then (if j < 50 then (if j = 48 then 0x7b3fb45f965fd4a22fff2dbe33913b683a8 else 0) else (if j = 50 then 0x2238a553c049ce5ffce137be73d922f7945 else 0)) else (if j < 61 then (if j = 52 then 0x126c550d13ffcc2f2120515fad9114f1c83 else 0) else (if j = 61 then 0x857e99036a4d39b1652d4a7ff39fac35570 else 0)))) else (if j < 108 then (if j < 87 then (if j = 73 then 0x11b3e5c7cd39d4cfc09f2c3bc534d7ffd71 else 0) else (if j < 98 then (if j = 87 then 0x69c01d85444ad70e7922dbd88628d4da541 else 0) else (if j = 98 then 0x797ff5575333d9e42be13531b3c54f9ef57 else 0))) else (if j < 138 then (if j < 129 then (if j = 108 then 0x79bff8975637746449503439159748515ad else 0) else (if j = 129 then 0x82fff533505f15d377af31f844756467798 else 0)) else (if j < 143 then (if j = 138 then 0x6e001cf13d51dc7ea0d2c992f678cef556a else 0) else (if j = 143 then 0x7a7ff9837337f422e15449bd04e7933a954 else 0))))) else (if j < 244 then (if j < 216 then (if j < 173 then (if j = 146 then 0x89fff76b8658ba10f95e4afcb33bbf52534 else 0) else (if j < 207 then (if j = 173 then 0x81001dfcbb4cdb0f3517f052e4b90af011a else 0) else (if j = 207 then 0x932e58cb0fd4d1fad3c31d43ff4f7ffd02 else 0))) else (if j < 232 then (if j < 219 then (if j = 216 then 0x7cbe5553543fd673cfff26f6f3719c8bf4f else 0) else (if j = 219 then 0x8abff7035d5038933d4b36b6c4238b6698c else 0)) else (if j < 241 then (if j = 232 then 0x26b4160b6044133f94f538fff4611ad499a else 0) else (if j = 241 then 0x7e7ff8637b3d38e2dd332f3c84678a5358c else 0)))) else (if j < 293 then (if j < 257 then (if j < 246 then (if j = 244 then 0x123595bb942f56cffcd620fe261502ee95a else 0) else (if j = 246 then 0x8ffff82f5f587562414f59f6d423c847d3c else 0)) else (if j < 262 then (if j = 257 then 0x73fff53f9343d7927bf72b3794350f83bb1 else 0) else (if j = 262 then 0x24b5f5a3b64654ee44ea3833c5f11affd4f else 0))) else (if j < 346 then (if j < 343 then (if j = 293 then 0x2139b4cfb03fd14ffd0b2fbe44f153f3502 else 0) else (if j = 343 then 0x91401cf1034edf0ed4e1e2cd655d26f115f else 0)) else (if j < 356 then (if j = 346 then 0x91001cc50056187eed34ed14b42d47da147 else 0) else (if j = 356 then 0x18edd5e4daf48ffe51494d56fdc4fdffcee else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 365 then (if j = 255 then 0x800014a1a364e7aafa6a5f177a3982a8a5b else 0) else (if j < 372 then (if j = 365 then 0x80001821d525ef165b067858f7d9fc77ebf else 0) else (if j = 372 then 0x800018ad4d51a9f99e3d8657c8c234961b0 else 0))) else (if j < 393 then (if j = 379 then 0x8000185b5000e22e4ce2592319661d885d3 else 0) else (if j < 401 then (if j = 393 then 0x803ffb0daa43fab24a4836dc4bedb2b89d3 else 0) else (if j = 401 then 0x803838b801bea368d26d752bc6714480291 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 205 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 205 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 205 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 205 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 205 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 205 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 205 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 205 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 205 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 205 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 205 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 205 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 205 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 205 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 205 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 205 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 205 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 205 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 205 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 205 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 205 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 205 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 205 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 205 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 205 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 205 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 205. -/
theorem checked : Rows 205 206 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row205

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
