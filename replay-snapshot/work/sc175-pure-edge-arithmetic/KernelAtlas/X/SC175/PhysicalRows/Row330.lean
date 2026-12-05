import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row330

private def orth (j : Nat) : Nat := (if j < 169 then (if j < 77 then (if j < 35 then (if j = 16 then 0x1eb8b3efc24b143fecd94b7ff47cebf38fc else 0) else (if j < 43 then (if j = 35 then 0x11ee43c3825d99b20bfb397ff3a90864799 else 0) else (if j = 43 then 0x147664d7c643551ffca845bf84c09af295f else 0))) else (if j < 109 then (if j < 97 then (if j = 77 then 0x843ffe6096509bced120f3d7241d08e9909 else 0) else (if j = 97 then 0x703ffe84ec4e20fe14a7dc54e61899f7943 else 0)) else (if j < 155 then (if j = 109 then 0x2af344c7494996efa50a50bff4f8e4ce963 else 0) else (if j = 155 then 0x833ffed4d2479d8e3cf4ea5675fcacee50b else 0)))) else (if j < 210 then (if j < 190 then (if j = 169 then 0x7afff490e9fe54ee65145b9d5e5c93ef0d8 else 0) else (if j < 191 then (if j = 190 then 0x1a378437b03ad81ffcd847bfb5a0a4efd1c else 0) else (if j = 191 then 0x837ffed0744562ce6cfbf8cf151d02f550f else 0))) else (if j < 299 then (if j < 289 then (if j = 210 then 0xcf3040fc45998c1ffc83e7ac4b8a262fff else 0) else (if j = 289 then 0x2c77141be351555e18f859f6e4d8ffffcf7 else 0)) else (if j < 325 then (if j = 299 then 0x21740477e03f984e20f8527725c8bbffd18 else 0) else (if j = 325 then 0x2739f3f3b049942ffced55ff9418d2ecd26 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 290 then (if j < 163 then (if j < 58 then (if j < 15 then (if j = 14 then 0x800018c24870a216b9f795632741756f279 else 0) else (if j < 25 then (if j = 15 then 0x803ff9f98e6ce2b9cda4762907ed7471e62 else 0) else (if j = 25 then 0x800017998d865ed92a3d909d299cc48f284 else 0))) else (if j < 149 then (if j < 87 then (if j = 58 then 0x800017f6374d6546d68e9260777553702c0 else 0) else (if j = 87 then 0x803ff93d9056df8b36026e6c38d93c78232 else 0)) else (if j < 150 then (if j = 149 then 0x800019f5b496a237dd5c95dcfa315f7820f else 0) else (if j = 150 then 0x80001915b18fd87981e59edb5964cb90e68 else 0)))) else (if j < 235 then (if j < 204 then (if j < 177 then (if j = 163 then 0x80001951619c174852539edc199cb486a8f else 0) else (if j = 177 then 0x8000177e57975e65aa1e72a5a9713b6d690 else 0)) else (if j < 230 then (if j = 204 then 0x8000187a7d5e60271625912477855f69291 else 0) else (if j = 230 then 0x80001949639922391d7d9a9be9d559859f3 else 0))) else (if j < 279 then (if j < 255 then (if j = 235 then 0x80001931bb542805ceb69bdda6fd6177eb8 else 0) else (if j = 255 then 0x803ff4ea8a69373541d5b7dca83884af608 else 0)) else (if j < 287 then (if j = 279 then 0x80001646139aa2355a786f62c9a5686ca94 else 0) else (if j = 287 then 0x80001921888697398644995a9980b89428a else 0))))) else (if j < 372 then (if j < 336 then (if j < 317 then (if j = 290 then 0x8000184de87f9cea719c9adb39554f8e206 else 0) else (if j < 333 then (if j = 317 then 0x803ff706ea9b954675f5819d9a1932b259f else 0) else (if j = 333 then 0x80001a5d5e9b96f7e635a29af8dd517f244 else 0))) else (if j < 362 then (if j < 346 then (if j = 336 then 0x800017cdd5791c59ce1c8f5b69510493269 else 0) else (if j = 346 then 0x803ffbdd5081d61a05d0612ca72a1b72603 else 0)) else (if j < 365 then (if j = 362 then 0x803ff8a1b33c6a6b31c36b6718a9e76e618 else 0) else (if j = 365 then 0x803ff78d616ee6c9de1f8aeae6c4bf726ed else 0)))) else (if j < 396 then (if j < 383 then (if j < 375 then (if j = 372 then 0x803ff7668e3da5b55af26f623a0951bb55f else 0) else (if j = 375 then 0x80001852435bdc296e1c9624d6395484a67 else 0)) else (if j < 384 then (if j = 383 then 0x8000164a1e6c9b7b86066c6599ada676a0a else 0) else (if j = 384 then 0x80001979c56ee53632439cdf96f57b76a81 else 0))) else (if j < 400 then (if j < 398 then (if j = 396 then 0x803fff6dd36c59a585a7fd1f15712f5da1c else 0) else (if j = 398 then 0x803ff77df88bb2168d37bb5d97a0f490a1d else 0)) else (if j < 405 then (if j = 400 then 0x803fa45190649dbffdf0b1d6b525c0f1cfe else 0) else (if j = 405 then 0x803e4459468c617573ff81571784d8807cf else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 330 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 330 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 330 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 330 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 330 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 330 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 330 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 330 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 330 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 330 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 330 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 330 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 330 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 330 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 330 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 330 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 330 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 330 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 330 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 330 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 330 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 330 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 330 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 330 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 330 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 330 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 330. -/
theorem checked : Rows 330 331 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row330

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
