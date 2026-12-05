import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row365

private def orth (j : Nat) : Nat := (if j < 161 then (if j < 113 then (if j = 60 then 0x900014c159d5cf64bbfb3b927f356347f9c else 0) else (if j < 125 then (if j = 113 then 0x8200444138427ff39bca2e4fb617d1473da else 0) else (if j = 125 then 0x7f0104f552cf1383fbff3e548ee93c51785 else 0))) else (if j < 335 then (if j < 254 then (if j = 161 then 0x6f81a6054342bd12fba33352a4d7974fbff else 0) else (if j = 254 then 0x9100b3cd99cd4f2537ff580e5f018f42763 else 0)) else (if j < 387 then (if j = 335 then 0x78c015c1034d7e82a3c8239624efbf56bbc else 0) else (if j = 387 then 0x6780a5e0fc3b7ff39bbb301554c3d73f3e9 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 264 then (if j < 141 then (if j < 72 then (if j < 29 then (if j < 18 then (if j = 7 then 0x803ff9954f6f1cb75aee865d53e6d656ee8 else 0) else (if j < 24 then (if j = 18 then 0x8000192de360e2b6ce708fdf3272e95c2d8 else 0) else (if j = 24 then 0x800018960f6a24b64a478e6242badb5b6ad else 0))) else (if j < 33 then (if j = 29 then 0x803ff3ddc9c4c26c070543a042dab881f79 else 0) else (if j < 63 then (if j = 33 then 0x800016e5e87b9bd812af7463f22aa7742ef else 0) else (if j = 63 then 0x80001495999ca858fa0d77dca1d310852c0 else 0)))) else (if j < 130 then (if j < 104 then (if j = 72 then 0x803ff685d5c3dd49b53974a440feb848fd2 else 0) else (if j < 126 then (if j = 104 then 0x803ff5be4ab31709f18f72a5f09aeb50b84 else 0) else (if j = 126 then 0x8000157e5f6d2618cdfa67a21332ef86a6d else 0))) else (if j < 132 then (if j = 130 then 0x800015d6466fa4f7a25068a272e6f27b69f else 0) else (if j < 134 then (if j = 132 then 0x803ff47e5eafc36aded73ea0a37aa77cb86 else 0) else (if j = 134 then 0x803ff0feb2c88d882b0a582172fe8277f6a else 0))))) else (if j < 194 then (if j < 156 then (if j < 151 then (if j = 141 then 0x803ff43dbb6b6f26f2dbad99743e77536df else 0) else (if j < 152 then (if j = 151 then 0x803ff6a19db356fb959a77e5c12ee33cba6 else 0) else (if j = 152 then 0x800019cd557be42a756b7ed803febea2240 else 0))) else (if j < 159 then (if j = 156 then 0x80001a8a497dd4e9b163afa173d23d71e33 else 0) else (if j < 183 then (if j = 159 then 0x800018994a785dc80ad1869a8226ff6671c else 0) else (if j = 183 then 0x800013fe74672ae8961f63a1e2d31885273 else 0)))) else (if j < 218 then (if j < 205 then (if j = 194 then 0x80001a198161e679f18f81186386cc9de51 else 0) else (if j < 217 then (if j = 205 then 0x800017858f7d9fc77ebf821d525ef165b06 else 0) else (if j = 217 then 0x80001606495ce6e8c6236222532aef83a8c else 0))) else (if j < 236 then (if j < 221 then (if j = 218 then 0x80001771fd79a395ca9785620202dd62ee3 else 0) else (if j = 221 then 0x80001915b683e688a1668c17d4d2cf8523c else 0)) else (if j < 253 then (if j = 236 then 0x803ff65a2149270792d19f9ab5ca7e44ad5 else 0) else (if j = 253 then 0x803f6c7d59b9968ce001bb1bb036afad5e7 else 0)))))) else (if j < 330 then (if j < 296 then (if j < 271 then (if j < 267 then (if j = 264 then 0x803ff49d73b6453d72df36dfd2bea586bba else 0) else (if j < 268 then (if j = 267 then 0x803ff8e8fc759c78372092dbe45aaf5feb3 else 0) else (if j = 268 then 0x803ff321cfc519ab4de7736690a30d48b74 else 0))) else (if j < 272 then (if j = 271 then 0x803ff5167ac3dc57b1817622509acc5a7a8 else 0) else (if j < 283 then (if j = 272 then 0x8000189e6162e674da508e65224ed258eae else 0) else (if j = 283 then 0x8000150180a4e9a8edd87c9be1e3257eab9 else 0)))) else (if j < 314 then (if j < 297 then (if j = 296 then 0x8000158e356a6518665669e2c4929b82e64 else 0) else (if j < 313 then (if j = 297 then 0x803ff46221c7df19216f72a5d36e4f5d33b else 0) else (if j = 313 then 0x8000171235682118b62967635356be81a96 else 0))) else (if j < 321 then (if j < 316 then (if j = 314 then 0x8000188dd96ca0d70a83871f839eab656c6 else 0) else (if j = 316 then 0x803d26f1d95618c797a18b52318b2f47fff else 0)) else (if j < 328 then (if j = 321 then 0x803ff731e250dda8e2fd971c87166049a91 else 0) else (if j = 328 then 0x800017ade2701c9896846d6452da96796d5 else 0))))) else (if j < 357 then (if j < 345 then (if j < 340 then (if j = 330 then 0x803ff8aeae6c4bf726ed78d616ee6c9de1f else 0) else (if j < 341 then (if j = 340 then 0x8000155584876699f226745d3296f88de88 else 0) else (if j = 341 then 0x800019dd6473668a914c80d7e55683a760b else 0))) else (if j < 348 then (if j = 345 then 0x803ffd0e396c52e1734807ea50ca5ab1bea else 0) else (if j < 354 then (if j = 348 then 0x803f0649dc31619ffdb5571a83ca1aefe31 else 0) else (if j = 354 then 0x803ff719196c68678b09a25be6ce1966a53 else 0)))) else (if j < 375 then (if j < 359 then (if j = 357 then 0x803ff4413ae9ad37317155e2fa3184a55d6 else 0) else (if j < 364 then (if j = 359 then 0x803ff86d8ab05b6b7d0570a753d64745b77 else 0) else (if j = 364 then 0x803ff6d2bf6997e7ba7b7515a5b289a0e59 else 0))) else (if j < 394 then (if j < 382 then (if j = 375 then 0x803d48e58c5a1f94fb9c4268e249e47d7ff else 0) else (if j = 382 then 0x803ff3c9cb635e7a8f2db157a39ed726769 else 0)) else (if j < 398 then (if j = 394 then 0x803da7d3ff7ad3377d0f63fe36559f6c1aa else 0) else (if j = 398 then 0x8000154e0699685a29345a6159aeaa735a1 else 0)))))))

private theorem window0 : allNat 16 (fun d => checkPair 365 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 365 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 365 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 365 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 365 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 365 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 365 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 365 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 365 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 365 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 365 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 365 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 365 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 365 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 365 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 365 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 365 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 365 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 365 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 365 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 365 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 365 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 365 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 365 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 365 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 365 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 365. -/
theorem checked : Rows 365 366 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row365

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
