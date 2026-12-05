import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row087
private def orth (j : Nat) : Nat := (if j < 221 then (if j < 159 then (if j < 135 then (if j < 120 then (if j = 103 then 0x6740121f9d56bad6a12c46be0303d653124 else 0) else (if j < 131 then (if j = 120 then 0x9e420ded30457f24c91cffd3b4f3673c132 else 0) else (if j = 131 then 0x7b0c38cfd713b2323e2499662dfff3cfcc else 0))) else (if j < 139 then (if j = 135 then 0xd7f95eb924ffcd3608d9d70d5ea22346ceb else 0) else (if j < 152 then (if j = 139 then 0x1a39840536403c6413ff7bd282c7673f3d5 else 0) else (if j = 152 then 0x86c01577a23cfa6638db71f7057349195bf else 0)))) else (if j < 189 then (if j < 174 then (if j = 159 then 0xa8401e898368056ea93cfd14b3d53aed0de else 0) else (if j < 181 then (if j = 174 then 0x94801de160403c85bcf1ed92e5a38d2b979 else 0) else (if j = 181 then 0x8d0014bf804fb9552d3378f8d4a33a3455e else 0))) else (if j < 205 then (if j < 194 then (if j = 189 then 0x2474c45d1d437a646fff8a1712474c3b39f else 0) else (if j = 194 then 0x6b0014636b2cbb68091246b8b567c43496b else 0)) else (if j < 215 then (if j = 205 then 0x96401dbd88628d4da541d85444ad70e7922 else 0) else (if j = 215 then 0xe5f4ae80fbf90bc61141ffce2d959050ce8 else 0))))) else (if j < 308 then (if j < 272 then (if j < 253 then (if j = 221 then 0x62c012bbd9477b8700e34dfc531bfd32d76 else 0) else (if j < 256 then (if j = 253 then 0x1ff274d0f851f9e3bfff7e9b7147944435a else 0) else (if j = 256 then 0x7f401377ba503b5624eb65be13777136561 else 0))) else (if j < 284 then (if j = 272 then 0x9b801e09a05e933e14acee88f7098dbd174 else 0) else (if j < 307 then (if j = 284 then 0x95016d1d18567f84c91fffd5941f2d4e13c else 0) else (if j = 307 then 0xd977be8cf0ffd1d5110ddfcf7d061c67091 else 0)))) else (if j < 341 then (if j < 311 then (if j = 308 then 0xb0401f29f05786fed0c4fe9503e4b1fe513 else 0) else (if j < 314 then (if j = 311 then 0x91812dcd733dbf65bcc0ffcf657f5a34182 else 0) else (if j = 314 then 0x93001e717f590e6ea0f3e88bd595afdd119 else 0))) else (if j < 369 then (if j < 349 then (if j = 341 then 0x6cc0149bc1323b776cbe593814e3c01b1b8 else 0) else (if j = 349 then 0x74c014177b463a5720fa4dbd548b6346d55 else 0)) else (if j < 380 then (if j = 369 then 0x163302c51f54fc04c3ef5fd1646f8f30bff else 0) else (if j = 380 then 0x73801e7d6f3e3b05a4e1e30fb4dbc2385a1 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 341 then (if j = 330 then 0x803ff6e6c38d93c7823293d9056df8b3602 else 0) else (if j < 349 then (if j = 341 then 0x800019a5718520e9e58b89db0895ae85243 else 0) else (if j = 349 then 0x800019b2267d5506ea6f8ed8b915be7326c else 0))) else (if j < 403 then (if j < 396 then (if j = 379 then 0x80001b670a08a57a89027ba388f626639ea else 0) else (if j = 396 then 0x80001a5234ae933925028420c979a682dd5 else 0)) else (if j < 404 then (if j = 403 then 0x803fd6a3ffa357f0fa0fa196556de2c69bd else 0) else (if j = 404 then 0x8035389e6071c01b92ce39aa16fa77596de else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 87 orth unbiased (87 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 1 (fun d => checkPair 87 orth unbiased (87 + (320 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 87 pass both released edge tests. -/
theorem checked : Rows 87 88 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row087

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
