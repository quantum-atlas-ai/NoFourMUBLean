import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row225
private def orth (j : Nat) : Nat := (if j < 302 then (if j < 251 then (if j < 237 then (if j < 230 then (if j = 229 then 0x8a7ff3a16581f5f33381565af2cfbb54b36 else 0) else (if j = 230 then 0x68c01ee0e3d49103f207e7560f08e65490a else 0)) else (if j < 250 then (if j = 237 then 0xe9f46e856c4f8f1fd0cfffcd75052ded507 else 0) else (if j = 250 then 0xebeb7e45734d4bcffd0cfc4ed51d57e8ce2 else 0))) else (if j < 279 then (if j < 266 then (if j = 251 then 0x833ce249539374544b783099b4b7ff48755 else 0) else (if j = 266 then 0xea715e08f353d3dffd00dec885bdf7df918 else 0)) else (if j < 290 then (if j = 279 then 0xe9f13ffced657352e991cf97f383f4678d2 else 0) else (if j = 290 then 0x82001eb931dad304b559d4141e7daa4fce8 else 0)))) else (if j < 371 then (if j < 337 then (if j < 325 then (if j = 302 then 0x8a3ff4299d6af593ef5b6e16c37f5b5bf34 else 0) else (if j = 325 then 0x8effb33fff55756399a08975f28b7f3d566 else 0)) else (if j < 358 then (if j = 337 then 0xd1b1df750a6530d4b54bb857e42fff55941 else 0) else (if j = 358 then 0xd27a9ffd594b7564acf9e6d20643c33ecf6 else 0))) else (if j < 390 then (if j < 388 then (if j = 371 then 0x93fff29bbc65361405a871faa2d37b56d05 else 0) else (if j = 388 then 0xe1b45e2d5d4d12dffcb9f687265d98d6d2a else 0)) else (if j < 394 then (if j = 390 then 0x6e001ec554e9cb2351cfe98e5ff4e956137 else 0) else (if j = 394 then 0xe2396ffd394e78a37529ea4d0497fb4ed2c else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 348 then (if j < 337 then (if j < 327 then (if j = 283 then 0x80001679ff8ca69a712b9b25c68983aed58 else 0) else (if j = 327 then 0x803ff931cd88e593ee709d1bebb1918054f else 0)) else (if j < 339 then (if j = 337 then 0x8000131a3882e8a8824c8862580d32a3df7 else 0) else (if j = 339 then 0x80001aca8e7c90774df4ac64e76d37a5958 else 0))) else (if j < 371 then (if j < 358 then (if j = 348 then 0x803f31fdcb61725b7a2da99e3ae001df940 else 0) else (if j = 358 then 0x800016328959197b66187465c6f97aabded else 0)) else (if j < 392 then (if j = 371 then 0x800018aa2f9558a55673889bd8c18996a0f else 0) else (if j = 392 then 0x803ff939997d8d4563f7aaefc39204bec77 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 225 orth unbiased (225 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 225 orth unbiased (225 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 225 orth unbiased (225 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 225 orth unbiased (225 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 225 orth unbiased (225 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 225 orth unbiased (225 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 225 orth unbiased (225 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 225 orth unbiased (225 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 225 orth unbiased (225 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 225 orth unbiased (225 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 225 orth unbiased (225 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 7 (fun d => checkPair 225 orth unbiased (225 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 225 pass both released edge tests. -/
theorem checked : Rows 225 226 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row225

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
