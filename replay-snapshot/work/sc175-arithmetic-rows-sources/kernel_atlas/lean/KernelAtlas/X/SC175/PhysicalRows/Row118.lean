import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row118

private def orth (j : Nat) : Nat := (if j < 210 then (if j < 109 then (if j < 43 then (if j < 16 then (if j < 2 then (if j = 0 then 0x81bff39d4a4efba3cfe670539273ad46fa3 else 0) else (if j = 2 then 0xe772bd9dbc57899fc8f5ffcc360d5de20d6 else 0)) else (if j < 35 then (if j = 16 then 0x7d3ff4e787503904d13b6f391473453d55d else 0) else (if j = 35 then 0xadc01de94dfa0eb59501d8cb7dc2255ccdd else 0))) else (if j < 77 then (if j < 67 then (if j = 43 then 0x7b3ff42fce48fa25b0f55878f393c53259e else 0) else (if j = 67 then 0xee359e7dcf5bc60f5cedf451b3993fffcf0 else 0)) else (if j < 84 then (if j = 77 then 0xd7b51d21215aff240d38ffd4a45b325a106 else 0) else (if j < 97 then (if j = 84 then 0x8d3ff42d438238329b803958032bfb57778 else 0) else (if j = 97 then 0xd13b3f0d5d45fcf4accee21004c7ff39164 else 0))))) else (if j < 155 then (if j < 147 then (if j < 128 then (if j = 109 then 0x813ff353c549bca5b90a573e43ab9f3f53b else 0) else (if j = 128 then 0x81fff2d54b6c3a53f3af3e920473eb463c8 else 0)) else (if j < 149 then (if j = 147 then 0x817ff46d7e3c79d48bb67d1113534852795 else 0) else (if j = 149 then 0x8d401dbd58ef48657998fdcb2e0d4c5ad1c else 0))) else (if j < 177 then (if j < 160 then (if j = 155 then 0xe5f92f394d417ff34d0ef81094abec414fb else 0) else (if j = 160 then 0xf3f24dc94b69879ffd26fc4da4ddbae34b7 else 0)) else (if j < 190 then (if j = 177 then 0xe4766eb5314d7ff32525f8cf4337c45a92d else 0) else (if j < 191 then (if j = 190 then 0x7e3ff4937e39faa65d375577d51ba73a559 else 0) else (if j = 191 then 0xc7b5ed29924bfdb4bcebffd0860f144bd32 else 0)))))) else (if j < 301 then (if j < 250 then (if j < 230 then (if j < 229 then (if j = 210 then 0x93001da4e5dc52f509d0d894ad5582648eb else 0) else (if j = 229 then 0x8cfff4411d617c02a3e6695840ffd753375 else 0)) else (if j < 237 then (if j = 230 then 0x73801df129d98c056dd9e5111edd3a4a142 else 0) else (if j = 237 then 0xd9388d661d610afe20cfffd344d0ebe7511 else 0))) else (if j < 266 then (if j < 251 then (if j = 250 then 0xe12fed85ec5e04ef2126ffd404b110e9cdf else 0) else (if j = 251 then 0x86fd132d2173f893cbca47d8233bff4577e else 0)) else (if j < 279 then (if j = 266 then 0xef7aae19805eca7ffcd9f70b351d88ef0e6 else 0) else (if j < 290 then (if j = 279 then 0xf1b67f510a51ff324158ebd43307ff598e8 else 0) else (if j = 290 then 0x8b001d997de04d76592ecf0eee2df24713d else 0))))) else (if j < 339 then (if j < 325 then (if j < 302 then (if j = 301 then 0x847ff08604960a4e574a60509351d9ce78f else 0) else (if j = 302 then 0x8e7ff4d96944fb7323cf83d431737b5c766 else 0)) else (if j < 337 then (if j = 325 then 0x85bff497c6523a63f52a807863537731169 else 0) else (if j = 337 then 0xd5f5eec92655f9547d1dd01523dfff48159 else 0))) else (if j < 371 then (if j < 358 then (if j = 339 then 0x83bff4494c6d3a3323835213c3bb825b79f else 0) else (if j = 358 then 0xcebd3e7d8e3cbf34a0c6ffcfa69b873011a else 0)) else (if j < 390 then (if j = 371 then 0x8afff3df885f3aa44949683cb38f5b51512 else 0) else (if j < 394 then (if j = 390 then 0x79401e1987f006e4d590ea8a8fe52b4e551 else 0) else (if j = 394 then 0xd73a4e496d44ff73b10bffcca5278649d41 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 358 then (if j < 339 then (if j = 155 then 0x800016f20273dcf9225a5e1f970df69c266 else 0) else (if j = 339 then 0x80001a0e6a89d30765e38521c819bf93dbc else 0)) else (if j < 371 then (if j = 358 then 0x800016f25e5e16db3a335c21e6a9f5a2e46 else 0) else (if j = 371 then 0x800017e2479b17652a9473d8e889f48ca5c else 0))) else (if j < 392 then (if j < 390 then (if j = 379 then 0x80373dda33005bc9d625c023b575a3a9d1d else 0) else (if j = 390 then 0x800017762599a37831556163b5ea569122c else 0)) else (if j < 401 then (if j = 392 then 0x803ff90dc27a12b4bbba886c621aaeb8902 else 0) else (if j = 401 then 0x803ff19475df995987b18ccddae2b1346b7 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 118 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 118 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 118 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 118 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 118 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 118 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 118 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 118 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 118 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 118 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 118 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 118 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 118 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 118 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 118 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 118 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 118 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 118 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 118 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 118 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 118 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 118 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 118 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 118 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 118 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 118 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 118. -/
theorem checked : Rows 118 119 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row118

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
