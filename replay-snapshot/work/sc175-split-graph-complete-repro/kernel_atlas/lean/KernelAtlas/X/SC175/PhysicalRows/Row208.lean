import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row208

private def orth (j : Nat) : Nat := (if j < 168 then (if j < 100 then (if j < 72 then (if j < 22 then (if j < 7 then (if j = 4 then 0x9b001533529ed5008776377db5793231bf2 else 0) else (if j = 7 then 0x7ebffff0d05112bfd0d1fd968374dff5910 else 0)) else (if j < 46 then (if j = 22 then 0x2b3540f68577ff1f5bd40faa1aba58c514 else 0) else (if j = 46 then 0x78bfff8131620a8f54eae5e2e35492e254b else 0))) else (if j < 83 then (if j < 80 then (if j = 72 then 0x25f6c4635d58d21ffd084dbd53f524e4942 else 0) else (if j = 80 then 0x7e0204cb299758d1eb413ebff4957f44b51 else 0)) else (if j < 94 then (if j = 83 then 0x753ff47922de536f25465798ee2918eb0c5 else 0) else (if j = 94 then 0x1235335f9166ce3ffd1b57faa33d65fa8da else 0)))) else (if j < 141 then (if j < 111 then (if j < 104 then (if j = 100 then 0x8800157b388359a24b314477a5453758f8a else 0) else (if j = 104 then 0x20712443386a0efffd21493ed3fda9d50f3 else 0)) else (if j < 122 then (if j = 111 then 0x76c013c7459099036f1e50bbf3ed8152f38 else 0) else (if j = 122 then 0xfad059b5d6efc707d9c607a21e7ff61cde else 0))) else (if j < 157 then (if j < 151 then (if j = 141 then 0x7fffffd54a5ecbfe9ce0d2df156058f214c else 0) else (if j = 151 then 0x2034d3a3625c91affd2b4cbb44bd6cf10bb else 0)) else (if j < 158 then (if j = 157 then 0x773ff52565cd950ecd194e5bbe0d6bc9cf7 else 0) else (if j = 158 then 0xa710613814cfeb13590457ff233c566503 else 0))))) else (if j < 267 then (if j < 224 then (if j < 180 then (if j < 178 then (if j = 168 then 0x73fff41577d74f0f6d5c591b8e298cd1489 else 0) else (if j = 178 then 0x7ebe3ffd144b518f24e0e19c65406efa10e else 0)) else (if j < 182 then (if j = 180 then 0x70bf43f8ecda107ee9ed5f8dde4934ffce1 else 0) else (if j = 182 then 0x6f7ff35169d68cef25d26bd4ad9d90e6c75 else 0))) else (if j < 259 then (if j < 236 then (if j = 224 then 0x72bff44139c9cd3f75e14e100edd90e14fd else 0) else (if j = 236 then 0x897f8fc11b4b553ee4bde41495c08fffd2a else 0)) else (if j < 265 then (if j = 259 then 0x10ef857f5a4d3ff2ad6937fb520b7a7a189 else 0) else (if j = 265 then 0x7b4015b7537e1840b7972dbde4e54851ba5 else 0)))) else (if j < 297 then (if j < 271 then (if j < 268 then (if j = 267 then 0x713faffcf25eca5f2126ea5d33d8cef58eb else 0) else (if j = 268 then 0x1b71b277356f105ffd6e5e3cc3a9abdd0b3 else 0)) else (if j < 275 then (if j = 271 then 0x3231f4ab055ed31fb9374e7ff4256bbe95b else 0) else (if j = 275 then 0xf3ab603564d3bd221b1497ff23fa46311d else 0))) else (if j < 353 then (if j < 321 then (if j = 297 then 0x2732e3ff1f6491bfdd3d57fff35d56c8953 else 0) else (if j = 321 then 0x79bcbf68f85712ae610fde15d540dbffd02 else 0)) else (if j < 359 then (if j = 353 then 0x7e7ffef9105ad27f00e0e7593448ccecd40 else 0) else (if j = 359 then 0x1eb824afaf59903fe8c33e7914f128ffd12 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j < 354 then (if j < 327 then (if j = 305 then 0x80001ae29c6ce2f6b51dab9706127ca614a else 0) else (if j = 327 then 0x803d3b0599703ff1c975734ef76bed9811d else 0)) else (if j < 373 then (if j = 354 then 0x800015e5768f67762ad480d657aaaf86de4 else 0) else (if j = 373 then 0x8000184ee66ade97e17a8ea3b63a3c721fa else 0))) else (if j < 403 then (if j < 397 then (if j = 374 then 0x80001c315590531925e5a815a80dbd939f9 else 0) else (if j = 397 then 0x803ff6a6c685172ac15c88950b89c5a0966 else 0)) else (if j < 404 then (if j = 403 then 0x802f99b34eb11480063983dac622926fe6d else 0) else (if j < 405 then (if j = 404 then 0x803ff43dcc7e1b193330c71a3481eaa619e else 0) else (if j = 405 then 0x803ff714f7ce10e69b586bab076eb093cc8 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 208 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 208 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 208 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 208 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 208 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 208 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 208 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 208 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 208 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 208 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 208 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 208 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 208 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 208 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 208 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 208 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 208 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 208 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 208 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 208 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 208 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 208 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 208 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 208 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 208 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 208. -/
theorem checked : Rows 208 209 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row208

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
