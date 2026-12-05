import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row168
private def orth (j : Nat) : Nat := (if j < 266 then (if j < 237 then (if j < 208 then (if j < 191 then (if j = 177 then 0x79ffffc116e8d8b51c85ec8aefa8c052dac else 0) else (if j = 191 then 0x703fff1972ea93a6245bfb8c2dcd44301da else 0)) else (if j < 229 then (if j = 208 then 0x8c7ff591b8e298cd148941577d74f0f6d5c else 0) else (if j = 229 then 0x2b7393e940d8d494bbec5b513ffd0b4ab4d else 0))) else (if j < 250 then (if j < 245 then (if j = 237 then 0x8000144f2f461715d7c055f7d671123f383 else 0) else (if j = 245 then 0x113404d1633cf8c3b3ff3f8bb707c9473a1 else 0)) else (if j < 251 then (if j = 250 then 0x53001403a7495204ebd94538c7e9661979a else 0) else (if j = 251 then 0x2b383470efe7d5041fff4756ef14da46bbd else 0)))) else (if j < 336 then (if j < 287 then (if j < 279 then (if j = 266 then 0x95c0137b4c31941823c749bcd3a51947fec else 0) else (if j = 279 then 0x7c7dfe2902d59e15d4c9da8e5ffced5d550 else 0)) else (if j < 302 then (if j = 287 then 0x26e73613142bf63e3ff1b12e94f83313cc else 0) else (if j = 302 then 0x1eb312bd76e0d15523fc5e8b3ffd5243b75 else 0))) else (if j < 339 then (if j < 337 then (if j = 336 then 0xadf3496635fd3483ff31cc88ffc435b99 else 0) else (if j = 337 then 0x79bffec8dde258e5fcdbd1d0cf2c945ade3 else 0)) else (if j < 358 then (if j = 339 then 0x1e74c4054becce048fff424cbf99614c3b6 else 0) else (if j < 388 then (if j = 358 then 0x6c7ffdf17cdc1186e0c9de8ebd61363c21d else 0) else (if j = 388 then 0x970014fb6226959667d43fbeb50cda55ba4 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 348 then (if j = 333 then 0x80001c51af8954493189aa60c709c775dec else 0) else (if j < 376 then (if j = 348 then 0x803ff8b1f8123a28c1c2a94e69c2c1226bb else 0) else (if j = 376 then 0x803ff7365b6e621a6d646d565991c0a7e23 else 0))) else (if j < 392 then (if j < 388 then (if j = 385 then 0x800010eeb9b58639178e7758988a4f8261f else 0) else (if j = 388 then 0x8000191e4785a9c531739a5838a6526adef else 0)) else (if j < 398 then (if j = 392 then 0x80001b1db04563a4c708945ef5ce6759e7e else 0) else (if j = 398 then 0x803ff566b0566a8bfcf7b95c6a99b033a30 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 168 orth unbiased (168 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 168 pass both released edge tests. -/
theorem checked : Rows 168 169 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row168

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
