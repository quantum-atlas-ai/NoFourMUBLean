import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row169
private def orth (j : Nat) : Nat := (if j < 275 then (if j < 211 then (if j < 184 then (if j < 178 then (if j = 172 then 0xab306e7da1596f4d374207ff519105cfb7 else 0) else (if j = 178 then 0x7dbffd4d1ae096e4c971da980c50f65bd9d else 0)) else (if j < 193 then (if j = 184 then 0x8e7fc50185de0ceff4f863c8cffd20e253d else 0) else (if j < 197 then (if j = 193 then 0x11f7e6a8f4ffd3d20ba52d56ff1cce5cfd5 else 0) else (if j = 197 then 0x83b9c5d9c6cfce7e98f7600e1ffd42ce524 else 0)))) else (if j < 261 then (if j < 222 then (if j = 211 then 0x8a3ec57515e1cdcffd2b5ac51e454ed9600 else 0) else (if j < 259 then (if j = 222 then 0x86bdc559abe3cd7fbcab4810bffd24ef4f5 else 0) else (if j = 259 then 0x738018497b3eb73343373f97849b725679a else 0))) else (if j < 263 then (if j = 261 then 0x2abd24f94dffcc94b78151935e991f3afd5 else 0) else (if j < 267 then (if j = 263 then 0x23f5a5f927ee9133a3a64112bffd0859b63 else 0) else (if j = 267 then 0x827ffd593ce11c54c0f5e7d2cee14f580ce else 0))))) else (if j < 312 then (if j < 292 then (if j < 291 then (if j = 275 then 0x5a4176f58b23fd043b4a351725a7693abff else 0) else (if j = 291 then 0x233536b10df651040f5b3b184cd5314b3ff else 0)) else (if j < 294 then (if j = 292 then 0x16372427d42a13771b7e347ba42d6341fff else 0) else (if j < 309 then (if j = 294 then 0xcecaa64a0228bfff000b3e4c56c797eb94b else 0) else (if j = 309 then 0xd14c290d8b007aff909e384ca613aee0da0 else 0)))) else (if j < 364 then (if j < 322 then (if j = 312 then 0x30be647162ffcb14aba94f8c4f895d427b5 else 0) else (if j < 330 then (if j = 322 then 0x7bc53cbe22bd4d59bca37bff5a4f03f3cd else 0) else (if j = 330 then 0x857ff5b9d5e5c93ef0d8490e9fe54ee6514 else 0))) else (if j < 381 then (if j = 364 then 0x877e14d57be64e9ffccf5749af0915e619c else 0) else (if j < 395 then (if j = 381 then 0x1ebbd5712affcf135bb4350e9f753753be0 else 0) else (if j = 395 then 0x6fc2c8b943207bd4673945590397903a3ff else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j < 374 then (if j < 354 then (if j = 353 then 0x800016fe967721782dac6261f78674969aa else 0) else (if j = 354 then 0x800015f9da7860c7bacf63e146ca5c92206 else 0)) else (if j < 381 then (if j = 374 then 0x80001acde68b16397d79916118b9c097561 else 0) else (if j = 381 then 0x800019b287709d07c58a7d6297363c9a571 else 0))) else (if j < 405 then (if j < 404 then (if j = 402 then 0x803ff31646f14ee9e9c74228bde8f7b6921 else 0) else (if j = 404 then 0x803ff4c6742f56dd3ee1a95c8bcda56396d else 0)) else (if j < 406 then (if j = 405 then 0x803ffa213ea814e42f42599817e337845d9 else 0) else (if j = 406 then 0x800019bdc3a0cffa01cb859bb7ce0da29a5 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 169 orth unbiased (169 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 15 (fun d => checkPair 169 orth unbiased (169 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 169 pass both released edge tests. -/
theorem checked : Rows 169 170 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 15)] (by decide +kernel)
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
end Row169

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
