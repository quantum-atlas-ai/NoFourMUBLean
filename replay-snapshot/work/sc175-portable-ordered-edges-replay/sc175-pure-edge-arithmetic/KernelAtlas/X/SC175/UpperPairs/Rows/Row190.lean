import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row190
private def orth (j : Nat) : Nat := (if j < 270 then (if j < 222 then (if j < 203 then (if j < 197 then (if j = 193 then 0x807ff4bf7f55d663d7a0497672f55e79b74 else 0) else (if j = 197 then 0xf47792efff64883f455f657d70ed7ef9cf4 else 0)) else (if j < 211 then (if j = 203 then 0x95c014b4cae8522e6dac5f151e04f7f54e6 else 0) else (if j = 211 then 0xd8f8c463af4f520f7cfe427ff3a92ae4553 else 0))) else (if j < 259 then (if j < 225 then (if j = 222 then 0xdcf2d3e3d8624e0d996162b2738972ffcfb else 0) else (if j = 225 then 0x79fff60b5e42fc342d47357b53e35b609a1 else 0)) else (if j < 261 then (if j = 259 then 0xf2b67fc49d5c181f2cb6ffd343350afd101 else 0) else (if j < 263 then (if j = 261 then 0x867ff36364a194a3571f52bf24e96527f87 else 0) else (if j = 263 then 0x813ff38f907191442baa51f891c9a56777b else 0))))) else (if j < 330 then (if j < 291 then (if j < 275 then (if j = 270 then 0x8bbff32765647d23d17b45f4828b9489946 else 0) else (if j = 275 then 0xebad1fc8a96513cdd520dcd8b4ecf7ffcd2 else 0)) else (if j < 304 then (if j = 291 then 0x71bff52f807b93822f853ff9f5313c40fd7 else 0) else (if j < 312 then (if j = 304 then 0x847f962f933f3dd31147363ff3a37f5ad57 else 0) else (if j = 312 then 0x8abd838758959383675f4ebff389a33ab59 else 0)))) else (if j < 374 then (if j < 364 then (if j = 330 then 0xe637847bfb5a0a4efd1c437b03ad81ffcd8 else 0) else (if j = 364 then 0xe337039ff7548fff190b51bbf2ed0dffd34 else 0)) else (if j < 381 then (if j = 374 then 0xf66e8ffc6a5757aef504fe5633cd10f54cb else 0) else (if j < 395 then (if j = 381 then 0x83bff43b94711262c3c53c3ef2b1835cf80 else 0) else (if j = 395 then 0xf56d1ffcca5ed1fe88fbdfa194c4a2ecce3 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 407 then (if j = 405 then 0x803ff3998ea3a77337babf5ea379c2b09b7 else 0) else (if j = 407 then 0x8033e85211cc60ba7c017de31585ea79ea6 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 190 orth unbiased (190 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 10 (fun d => checkPair 190 orth unbiased (190 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 190 pass both released edge tests. -/
theorem checked : Rows 190 191 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row190

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
