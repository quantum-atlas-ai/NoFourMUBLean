import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row118
private def orth (j : Nat) : Nat := (if j < 251 then (if j < 190 then (if j < 155 then (if j < 147 then (if j = 128 then 0x81fff2d54b6c3a53f3af3e920473eb463c8 else 0) else (if j < 149 then (if j = 147 then 0x817ff46d7e3c79d48bb67d1113534852795 else 0) else (if j = 149 then 0x8d401dbd58ef48657998fdcb2e0d4c5ad1c else 0))) else (if j < 160 then (if j = 155 then 0xe5f92f394d417ff34d0ef81094abec414fb else 0) else (if j < 177 then (if j = 160 then 0xf3f24dc94b69879ffd26fc4da4ddbae34b7 else 0) else (if j = 177 then 0xe4766eb5314d7ff32525f8cf4337c45a92d else 0)))) else (if j < 229 then (if j < 191 then (if j = 190 then 0x7e3ff4937e39faa65d375577d51ba73a559 else 0) else (if j < 210 then (if j = 191 then 0xc7b5ed29924bfdb4bcebffd0860f144bd32 else 0) else (if j = 210 then 0x93001da4e5dc52f509d0d894ad5582648eb else 0))) else (if j < 237 then (if j < 230 then (if j = 229 then 0x8cfff4411d617c02a3e6695840ffd753375 else 0) else (if j = 230 then 0x73801df129d98c056dd9e5111edd3a4a142 else 0)) else (if j < 250 then (if j = 237 then 0xd9388d661d610afe20cfffd344d0ebe7511 else 0) else (if j = 250 then 0xe12fed85ec5e04ef2126ffd404b110e9cdf else 0))))) else (if j < 325 then (if j < 290 then (if j < 266 then (if j = 251 then 0x86fd132d2173f893cbca47d8233bff4577e else 0) else (if j < 279 then (if j = 266 then 0xef7aae19805eca7ffcd9f70b351d88ef0e6 else 0) else (if j = 279 then 0xf1b67f510a51ff324158ebd43307ff598e8 else 0))) else (if j < 301 then (if j = 290 then 0x8b001d997de04d76592ecf0eee2df24713d else 0) else (if j < 302 then (if j = 301 then 0x847ff08604960a4e574a60509351d9ce78f else 0) else (if j = 302 then 0x8e7ff4d96944fb7323cf83d431737b5c766 else 0)))) else (if j < 358 then (if j < 337 then (if j = 325 then 0x85bff497c6523a63f52a807863537731169 else 0) else (if j < 339 then (if j = 337 then 0xd5f5eec92655f9547d1dd01523dfff48159 else 0) else (if j = 339 then 0x83bff4494c6d3a3323835213c3bb825b79f else 0))) else (if j < 390 then (if j < 371 then (if j = 358 then 0xcebd3e7d8e3cbf34a0c6ffcfa69b873011a else 0) else (if j = 371 then 0x8afff3df885f3aa44949683cb38f5b51512 else 0)) else (if j < 394 then (if j = 390 then 0x79401e1987f006e4d590ea8a8fe52b4e551 else 0) else (if j = 394 then 0xd73a4e496d44ff73b10bffcca5278649d41 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 358 then (if j < 339 then (if j = 155 then 0x800016f20273dcf9225a5e1f970df69c266 else 0) else (if j = 339 then 0x80001a0e6a89d30765e38521c819bf93dbc else 0)) else (if j < 371 then (if j = 358 then 0x800016f25e5e16db3a335c21e6a9f5a2e46 else 0) else (if j = 371 then 0x800017e2479b17652a9473d8e889f48ca5c else 0))) else (if j < 392 then (if j < 390 then (if j = 379 then 0x80373dda33005bc9d625c023b575a3a9d1d else 0) else (if j = 390 then 0x800017762599a37831556163b5ea569122c else 0)) else (if j < 401 then (if j = 392 then 0x803ff90dc27a12b4bbba886c621aaeb8902 else 0) else (if j = 401 then 0x803ff19475df995987b18ccddae2b1346b7 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 118 orth unbiased (118 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 2 (fun d => checkPair 118 orth unbiased (118 + (288 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 118 pass both released edge tests. -/
theorem checked : Rows 118 119 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row118

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
