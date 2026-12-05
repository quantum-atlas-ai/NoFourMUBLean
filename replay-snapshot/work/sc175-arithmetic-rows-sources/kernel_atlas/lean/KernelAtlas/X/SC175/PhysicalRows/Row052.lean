import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row052

private def orth (j : Nat) : Nat := (if j < 205 then (if j < 125 then (if j < 60 then (if j < 30 then (if j < 24 then (if j = 18 then 0xf7ba360d71f5cd4fc8702c4d2ffcdafd9ae else 0) else (if j = 24 then 0xe97545c165e68feffc944b0a0f68cdeade2 else 0)) else (if j < 33 then (if j = 30 then 0x8040749d69de1213ffd9550edffd075775c else 0) else (if j = 33 then 0xaf819c190ddb25d528dbdfd02ffd525c4bc else 0))) else (if j < 103 then (if j < 96 then (if j = 60 then 0x800015992feb911347da34511eb92f59bda else 0) else (if j = 96 then 0x5f4014e539e851f40bcb4b131e81034afd7 else 0)) else (if j < 113 then (if j = 103 then 0x15791523b22c95240fff2cffa594d14d7e7 else 0) else (if j < 116 then (if j = 113 then 0x5fc0766d7f1dfa93d7d04c0bd4afdc437ff else 0) else (if j = 116 then 0x5e04670d634777d2cb8e1f99657730587ff else 0))))) else (if j < 159 then (if j < 130 then (if j < 126 then (if j = 125 then 0x6ec015a901ebd5d2a3e137d4dee0d95c7d2 else 0) else (if j = 126 then 0x80401dc578e0d415c0e2dd4cbda11c4fdfd else 0)) else (if j < 152 then (if j = 130 then 0x99401e5532e09d13b4fae40dbe70d76c571 else 0) else (if j < 156 then (if j = 152 then 0x1e39334bdb5bcd1453ff4b75a8bd8c17361 else 0) else (if j = 156 then 0x7800156d5e4e39c2f7b61896f6db5c5efa3 else 0)))) else (if j < 181 then (if j < 161 then (if j = 159 then 0xecaee62df5dd111e307033965ffcdcf3924 else 0) else (if j = 161 then 0x5485884d9639f322e7854bd1e3b36f56bff else 0)) else (if j < 183 then (if j = 181 then 0xb35931bcf440fe57bff3f7945e56225ffe else 0) else (if j < 194 then (if j = 183 then 0x84c01dc551d89505712fc88fbd4ce267a11 else 0) else (if j = 194 then 0x297cf49fe14c14e1efff33f86a8cff29b63 else 0)))))) else (if j < 308 then (if j < 240 then (if j < 217 then (if j < 209 then (if j = 205 then 0xedec5515fad9114f1c8350d13ffcc2f2120 else 0) else (if j = 209 then 0x67c015e9123f7de317d31118266795493e9 else 0)) else (if j < 218 then (if j = 217 then 0x7b001d795ddd5854b51de850bc4117599c6 else 0) else (if j < 221 then (if j = 218 then 0xe5edc5ade5d1ce7e9cdc668aeffcffd396c else 0) else (if j = 221 then 0x227d94d39145d5633fff407d37bccd44360 else 0)))) else (if j < 256 then (if j < 254 then (if j = 240 then 0xa3401e9961e79cd46474f6493fe5285511e else 0) else (if j = 254 then 0x7f00142d88e70f943fc955cbbebd5b4eba9 else 0)) else (if j < 272 then (if j = 256 then 0xff64377a3435075bbff453f2551193c79b else 0) else (if j < 282 then (if j = 272 then 0xe9b5b58d71e34c4ffcdc61447f9505d9de3 else 0) else (if j = 282 then 0x70c014b18337fa44b3a23bd0c6d7a546792 else 0))))) else (if j < 340 then (if j < 314 then (if j < 313 then (if j = 308 then 0xecb1b5859bed127fc03933136f04b8ffd86 else 0) else (if j = 313 then 0x87801dfdaae117e4d89eff0a5d2d684b57e else 0)) else (if j < 328 then (if j = 314 then 0xf870b54e01e74a3eecb149cd7ffd02f2937 else 0) else (if j < 335 then (if j = 328 then 0x99012d6954e220646ca9ffce0e3d744d4e9 else 0) else (if j = 335 then 0x5880183d4141377203b53455a357ab597f0 else 0)))) else (if j < 352 then (if j < 349 then (if j = 340 then 0xcb3879e1b50070cf50f241ced57379ca60d else 0) else (if j = 349 then 0x17785493de3f4ef44bff2dfec719343139e else 0)) else (if j < 361 then (if j = 352 then 0x8f41259534d8538393ea40d21ffd036434b else 0) else (if j < 387 then (if j = 361 then 0x68c0f4a14ef090e427b14890bd955247bff else 0) else (if j = 387 then 0x488457dd3a247a33dfa450d2f303d93dbff else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 377 then (if j < 355 then (if j = 349 then 0x8000198e02751d8871d37919d70e2ca2a06 else 0) else (if j = 355 then 0x80001a72785057faf170992196c9ba8b9e9 else 0)) else (if j < 386 then (if j = 377 then 0x800016c69ea09b388d5a78e278adae985bc else 0) else (if j = 386 then 0x8000182923a824fa016481da47f6279bdc2 else 0))) else (if j < 404 then (if j < 403 then (if j = 392 then 0x803cfa69863c7ff27e515652d8f7be8e546 else 0) else (if j = 403 then 0x803e2a4fff671af0d9ed53540989e9bee2b else 0)) else (if j < 405 then (if j = 404 then 0x800015424152179bd6ba5aa5d5e1fa95a72 else 0) else (if j < 407 then (if j = 405 then 0x803c45f506a6a2e2dbff9e8c294aaa58268 else 0) else (if j = 407 then 0x803459e6c4735d7c7c019ad9f869b3b9145 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 52 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 52 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 52 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 52 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 52 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 52 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 52 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 52 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 52 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 52 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 52 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 52 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 52 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 52 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 52 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 52 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 52 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 52 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 52 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 52 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 52 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 52 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 52 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 52 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 52 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 52 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 52. -/
theorem checked : Rows 52 53 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row052

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
