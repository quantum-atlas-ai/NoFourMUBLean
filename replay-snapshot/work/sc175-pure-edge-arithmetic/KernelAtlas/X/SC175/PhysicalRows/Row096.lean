import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row096

private def orth (j : Nat) : Nat := (if j < 146 then (if j < 52 then (if j < 34 then (if j < 20 then (if j < 10 then (if j = 3 then 0x9b40154137e354e347cd4493aee8fb57fa0 else 0) else (if j = 10 then 0xa74014a9d5dd8a4fecec6d06bf6923e0563 else 0)) else (if j < 28 then (if j = 20 then 0x1b226a9064a3ff157d4091a44df995e7ef else 0) else (if j = 28 then 0x8380158143e14f448fc140d1de69594efb2 else 0))) else (if j < 39 then (if j < 37 then (if j = 34 then 0x9440168d09ce544fd8e2580ccd8cedd9a1e else 0) else (if j = 37 then 0x984015b96de10d9ff8cb58082f190edadde else 0)) else (if j < 50 then (if j = 39 then 0x1832f5091c4dfff2dfb5055a576f4c537d2 else 0) else (if j = 50 then 0x7c00140b9e5010a60b944e38a5a18a3876b else 0)))) else (if j < 108 then (if j < 61 then (if j < 54 then (if j = 52 then 0xa0c014b131e81034afd74e539e851f40bcb else 0) else (if j = 54 then 0x2333770e2a23fc8eec01310f65ff73ebda4 else 0)) else (if j < 101 then (if j = 61 then 0xd03f1ffd36e3ce04c92add4d2c90a161270 else 0) else (if j = 101 then 0x3eec68933293ff2efce31d23477e7453ff else 0))) else (if j < 140 then (if j < 121 then (if j = 108 then 0xe2781e255de15b64e0a6ffce4e157248d03 else 0) else (if j = 121 then 0xab80e5eddae10cef348c43503ffd09ed533 else 0)) else (if j < 143 then (if j = 140 then 0x73664d5c357d21d7f5330df487dd56bfe else 0) else (if j = 143 then 0xdb3ffee147dd94e4f500ee0e9d2cff5a1ac else 0))))) else (if j < 244 then (if j < 227 then (if j < 214 then (if j < 207 then (if j = 146 then 0xeb7a2ffcf9e6d843f4ecdb8cdfa89170d88 else 0) else (if j = 207 then 0x97c134a979d990d42bde504e2ffd3958344 else 0)) else (if j < 219 then (if j = 214 then 0xbf4d949e900796fa047388ba53393e61ed else 0) else (if j = 219 then 0xf3b43f3cffe89dc43ca5f10dfffcf25a902 else 0))) else (if j < 241 then (if j < 232 then (if j = 227 then 0x132c77c5753f77430b673ed693af5f54fff else 0) else (if j = 232 then 0x8840151b8c451414ef9d45bc0611294db46 else 0)) else (if j < 242 then (if j = 241 then 0xe53adfc54ee8d67418b2ffca6e24fc57d76 else 0) else (if j = 242 then 0x15b62449523bbff387cd2491078bca4d77d else 0)))) else (if j < 300 then (if j < 285 then (if j < 246 then (if j = 244 then 0x984014dfc25355f2dfa44134d975423174a else 0) else (if j = 246 then 0xfcbafef08cf21d746cfde0535ffc986192d else 0)) else (if j < 293 then (if j = 285 then 0xb7c49531cbd64fefb4a6610d5ffce1e313c else 0) else (if j = 293 then 0x774013f3d148910547b042b5f681822bbc7 else 0))) else (if j < 356 then (if j < 320 then (if j = 300 then 0xa68015b1b8d7d24ef89b44d4ae2cf5f8940 else 0) else (if j = 320 then 0xbd88065a29c60ead7ce05f127ffd24d1cf3 else 0)) else (if j < 376 then (if j = 356 then 0xa5c0142984dd4f9503c45fcf8f513c45365 else 0) else (if j = 376 then 0xa2c0b4f1a9e750bffc744aceff44c9f2583 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 348 then (if j = 255 then 0x8000136a714532e9621b63e106929b8fde4 else 0) else (if j = 348 then 0x803ff9f9e651ed3879646394e5f2f9832a3 else 0)) else (if j < 394 then (if j = 392 then 0x803ffbc62b29e6b20f4f3f9879d600c19ff else 0) else (if j < 403 then (if j = 394 then 0x803ff7c2e2569f27b5f4a8da6a6da0659e6 else 0) else (if j = 403 then 0x803f994b0064ba80cd416acf388bff8c90f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 96 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 96 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 96 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 96 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 96 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 96 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 96 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 96 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 96 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 96 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 96 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 96 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 96 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 96 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 96 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 96 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 96 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 96 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 96 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 96 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 96 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 96 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 96 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 96 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 96 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 96 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 96. -/
theorem checked : Rows 96 97 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row096

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
