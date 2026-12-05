import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row002
private def orth (j : Nat) : Nat := (if j < 180 then (if j < 71 then (if j < 46 then (if j < 12 then (if j < 7 then (if j = 6 then 0xb34cfac746198fed4d7ffd4c2f521fbce8 else 0) else (if j = 7 then 0xe63864d3dc38fff548bd177773db86821a8 else 0)) else (if j < 45 then (if j = 12 then 0x1e347ffc8965539e5116ec9e440ce5ea0db else 0) else (if j = 45 then 0x80c014abcf4ed66dc0f74a7754b90cf1962 else 0))) else (if j < 62 then (if j < 57 then (if j = 46 then 0xd13d12839e5bfff4b12832f431dfbc9596a else 0) else (if j = 57 then 0x76401534c6e7547e756c521a3e64e7e250c else 0)) else (if j < 70 then (if j = 62 then 0x7040148d21d8506e0dd263d5fdcd46d94f5 else 0) else (if j = 70 then 0x8f801377d94e130e8d3f4eba64113ff6903 else 0)))) else (if j < 145 then (if j < 118 then (if j < 83 then (if j = 71 then 0x778013e3f762cfcdcd1759b7a2b555fd12b else 0) else (if j = 83 then 0x9500136fa26c5604336658bb134d4058379 else 0)) else (if j < 141 then (if j = 118 then 0x18f2bffcc360d5de20d6d9dbc57899fc8f5 else 0) else (if j = 141 then 0xe6b8c37fdc5c7fd2653e4a7e418bff650fe else 0))) else (if j < 168 then (if j < 157 then (if j = 145 then 0xcf72fb8e16617be7c7fddd8150c93ffd33 else 0) else (if j = 157 then 0x7f4013ebb14615544fd44c7911894e86b73 else 0)) else (if j < 172 then (if j = 168 then 0x8e8013cbc164d20347c8483962d93f603d4 else 0) else (if j < 178 then (if j = 172 then 0x9d81243f945852bec91f48bff37d58d295e else 0) else (if j = 178 then 0xf0fa150ff33ebd33ed0239ba9373ff5d122 else 0)))))) else (if j < 288 then (if j < 225 then (if j < 193 then (if j < 182 then (if j = 180 then 0xb182823f8a9253644f555bbff3118735773 else 0) else (if j = 182 then 0xaa005313c88151a23fc6453ff3dd1c387f9 else 0)) else (if j < 224 then (if j = 193 then 0x8500165114d0d93d512d4d9e7dad11c4157 else 0) else (if j = 224 then 0x9e40131bc36c8e03ebeb487e4101a55d3a1 else 0))) else (if j < 261 then (if j < 236 then (if j = 225 then 0x18ac5f0090669b4db0f6e154744924ffcff else 0) else (if j = 236 then 0xf3f285afe338bea37d06317ff363bd59d3f else 0)) else (if j < 263 then (if j = 261 then 0x59801500e0e290ae49ba66553d0905fbcdd else 0) else (if j < 270 then (if j = 263 then 0x74c01500c9d6557e35ba4b136f6911d615b else 0) else (if j = 270 then 0x1e7a8ffccd700f9e4ce8dd21f4309ff0501 else 0))))) else (if j < 312 then (if j < 301 then (if j < 292 then (if j = 288 then 0x7401e3f3e256d50d1d2f5b32347534ffd21 else 0) else (if j = 292 then 0x8e001283c9624f8ea56d5dfca29d7ee84fa else 0)) else (if j < 304 then (if j = 301 then 0x222dfe58016d62e333bae21aa2b92566761 else 0) else (if j = 304 then 0x15eebed8da5f5d2d60c8dad1d5c8f8ffd10 else 0))) else (if j < 322 then (if j < 321 then (if j = 312 then 0x4c0014dcdccece0e224a60cafdd13aff524 else 0) else (if j = 321 then 0xf137c53bde333c64512e293ff42f7260d5d else 0)) else (if j < 353 then (if j = 322 then 0x7e8012e3c051548ec14b59bca3751be8d35 else 0) else (if j < 373 then (if j = 353 then 0xe939144be842bff464e41f3c32b3a981d65 else 0) else (if j = 373 then 0xb086d3d7857f14836b6949fff3f96f47b4f else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 353 then (if j = 71 then 0x80001829a19cdfe7adfa9adfb6662b63648 else 0) else (if j < 354 then (if j = 353 then 0x800019cdfda11706f9dfa75e6719d66ee27 else 0) else (if j = 354 then 0x800018f53b9e19d6b6c6a25ee729b96da50 else 0))) else (if j < 385 then (if j = 379 then 0x8034daf76d005e49dd7a48adf9799960e85 else 0) else (if j < 404 then (if j = 385 then 0x800011e76c9d88c9caa7809de8264d865b1 else 0) else (if j = 404 then 0x803ff8c11877c6cef6b0622fd5f2e06a177 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 2 orth unbiased (2 + (384 + d))) = true :=
  by decide +kernel

private theorem window400 : allNat 6 (fun d => checkPair 2 orth unbiased (2 + (400 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 2 pass both released edge tests. -/
theorem checked : Rows 2 3 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window352
  · exact window368
  · exact window384
  · exact window400
end Row002

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
