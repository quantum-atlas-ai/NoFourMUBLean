import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row073
private def orth (j : Nat) : Nat := (if j < 205 then (if j < 139 then (if j < 116 then (if j < 86 then (if j = 79 then 0x8dfff53cf2e010dec5805618fdf125f24af else 0) else (if j < 113 then (if j = 86 then 0xf430e62b924cbdb1657f4a7c42cbff610df else 0) else (if j = 113 then 0x827fff1d3651512e6113d1dee63ca2e8cf6 else 0))) else (if j < 125 then (if j < 120 then (if j = 116 then 0x933fff48dd5a8b3ed97eeedf144917e489a else 0) else (if j = 120 then 0xf4b785bfb430fff2757d2d7dc36fd270103 else 0)) else (if j < 131 then (if j = 125 then 0x78c015d76e6a16b3533644f3a5153265fa5 else 0) else (if j = 131 then 0x8e7ff58d15d5d04f2565455b5e3969dcccd else 0)))) else (if j < 161 then (if j < 156 then (if j = 139 then 0x907ff4cd07ca8a5ec645534d5e7579f48f7 else 0) else (if j < 159 then (if j = 156 then 0x877ffec4d94fd52f4513f5d6c40913ef4ec else 0) else (if j = 159 then 0xe6f4942fbc584d1ef14c50b734b575ffcaa else 0))) else (if j < 174 then (if j < 167 then (if j = 161 then 0x89fffe8945650a9da573d463d54cedd24e9 else 0) else (if j = 167 then 0x94beb66c11d0fff23a8443924ddf997f0c2 else 0)) else (if j < 189 then (if j = 174 then 0xe3b476ff6741f8f269a94d7ff38f9955cfb else 0) else (if j = 189 then 0x8abff3f0d4e64ccf12065b921edd32fa49f else 0))))) else (if j < 284 then (if j < 253 then (if j < 209 then (if j = 205 then 0xeeb3e2c3bc534d7ffd715c7cd39d4cfc09f else 0) else (if j < 218 then (if j = 209 then 0x8cffffb8cc49524f791ff01d34a8c8f20b2 else 0) else (if j = 218 then 0xe13233bf505c4e7fdd735afff3518ad08f7 else 0))) else (if j < 272 then (if j < 254 then (if j = 253 then 0x82bff4dc8de7d1df3db045d3bf7105f3cff else 0) else (if j = 254 then 0x780154b7688f1572633f3f7ff4957a3f769 else 0)) else (if j < 282 then (if j = 272 then 0xd172b52b315190ef79534d3ff41d74c2948 else 0) else (if j = 282 then 0x86fffef10151170f04ced998e558adfe90f else 0)))) else (if j < 335 then (if j < 311 then (if j < 308 then (if j = 284 then 0xf43273ef5a4c3ff2edc1307b72c36d89148 else 0) else (if j = 308 then 0xddf3f4cfd24d908ea9134cb6a4e50fffd1d else 0)) else (if j < 314 then (if j = 311 then 0xe6b346f77a337e12c56a30bff3738e5d95f else 0) else (if j = 314 then 0xe772b44b94544c5ffd46463f34417fe7cc7 else 0))) else (if j < 369 then (if j < 355 then (if j = 335 then 0x883ffe351c58d0bf0927ea1fb3dcfed4117 else 0) else (if j = 355 then 0x82bfffb4d23d96ef3510efd54594cefc4ca else 0)) else (if j < 380 then (if j = 369 then 0x94bff49923dc4aff01d66216dda97aef06c else 0) else (if j = 380 then 0xe4ece693604ebbd1b5994bfff3238658921 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j = 377 then 0x800015bab390a0c6c5e0716068566b719ee else 0) else (if j < 404 then (if j = 397 then 0x8037b49e67a91c3ffc0d5ea0a9317ca7217 else 0) else (if j = 404 then 0x803ff76cfd7a50ab6b5cbd22444ed7abc4f else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 73 orth unbiased (73 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 15 (fun d => checkPair 73 orth unbiased (73 + (320 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 73 pass both released edge tests. -/
theorem checked : Rows 73 74 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 15)] (by decide +kernel)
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
end Row073

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
