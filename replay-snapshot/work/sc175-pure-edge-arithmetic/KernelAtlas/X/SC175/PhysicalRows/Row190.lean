import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row190

private def orth (j : Nat) : Nat := (if j < 203 then (if j < 105 then (if j < 57 then (if j < 12 then (if j < 6 then (if j = 4 then 0x92c014ad44d64d6e69c862571d6d70db0cf else 0) else (if j = 6 then 0x803ff49b8848bf4429322a7843136e8598b else 0)) else (if j < 22 then (if j = 12 then 0x7dfff41b51563b14c56f3c7083e77d8c960 else 0) else (if j = 22 then 0xf7f1cffcad674fbe3130ef9bf41cf7ef4ca else 0))) else (if j < 80 then (if j < 62 then (if j = 57 then 0x7e3ff3ef6382d3b4474b593743d1854c37f else 0) else (if j = 62 then 0x7cbff3af8f891162e3954abc13816a437be else 0)) else (if j < 100 then (if j = 80 then 0x69801590f1bd503dda3c57cbed855ef2d58 else 0) else (if j = 100 then 0x924015bd0adc953e0940525cedd91bd3d09 else 0)))) else (if j < 145 then (if j < 118 then (if j < 111 then (if j = 105 then 0xda79442fd54fd2bedd004078a4dd45ffcfa else 0) else (if j = 111 then 0x6e00152481dc970e11d1514e0f24efeed68 else 0)) else (if j < 122 then (if j = 118 then 0x823ff5577d51ba73a5594937e39faa65d37 else 0) else (if j = 122 then 0xe634fffd245dd1ae0cc9d3a065e477e6922 else 0))) else (if j < 184 then (if j < 158 then (if j = 145 then 0x8a3ed4939459bff2993e437bd247b76854d else 0) else (if j = 158 then 0xeaf5affcd659568e24d6e895c594c4fbcea else 0)) else (if j < 193 then (if j = 184 then 0xeab5a2fbaf53506fa15854bff2fd49e7509 else 0) else (if j < 197 then (if j = 193 then 0x807ff4bf7f55d663d7a0497672f55e79b74 else 0) else (if j = 197 then 0xf47792efff64883f455f657d70ed7ef9cf4 else 0)))))) else (if j < 275 then (if j < 259 then (if j < 222 then (if j < 211 then (if j = 203 then 0x95c014b4cae8522e6dac5f151e04f7f54e6 else 0) else (if j = 211 then 0xd8f8c463af4f520f7cfe427ff3a92ae4553 else 0)) else (if j < 225 then (if j = 222 then 0xdcf2d3e3d8624e0d996162b2738972ffcfb else 0) else (if j = 225 then 0x79fff60b5e42fc342d47357b53e35b609a1 else 0))) else (if j < 263 then (if j < 261 then (if j = 259 then 0xf2b67fc49d5c181f2cb6ffd343350afd101 else 0) else (if j = 261 then 0x867ff36364a194a3571f52bf24e96527f87 else 0)) else (if j < 270 then (if j = 263 then 0x813ff38f907191442baa51f891c9a56777b else 0) else (if j = 270 then 0x8bbff32765647d23d17b45f4828b9489946 else 0)))) else (if j < 330 then (if j < 304 then (if j < 291 then (if j = 275 then 0xebad1fc8a96513cdd520dcd8b4ecf7ffcd2 else 0) else (if j = 291 then 0x71bff52f807b93822f853ff9f5313c40fd7 else 0)) else (if j < 312 then (if j = 304 then 0x847f962f933f3dd31147363ff3a37f5ad57 else 0) else (if j = 312 then 0x8abd838758959383675f4ebff389a33ab59 else 0))) else (if j < 374 then (if j < 364 then (if j = 330 then 0xe637847bfb5a0a4efd1c437b03ad81ffcd8 else 0) else (if j = 364 then 0xe337039ff7548fff190b51bbf2ed0dffd34 else 0)) else (if j < 381 then (if j = 374 then 0xf66e8ffc6a5757aef504fe5633cd10f54cb else 0) else (if j < 395 then (if j = 381 then 0x83bff43b94711262c3c53c3ef2b1835cf80 else 0) else (if j = 395 then 0xf56d1ffcca5ed1fe88fbdfa194c4a2ecce3 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 407 then (if j = 405 then 0x803ff3998ea3a77337babf5ea379c2b09b7 else 0) else (if j = 407 then 0x8033e85211cc60ba7c017de31585ea79ea6 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 190 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 190 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 190 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 190 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 190 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 190 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 190 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 190 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 190 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 190 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 190 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 190 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 190 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 190 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 190 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 190 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 190 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 190 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 190 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 190 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 190 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 190 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 190 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 190 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 190 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 190 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 190. -/
theorem checked : Rows 190 191 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row190

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
