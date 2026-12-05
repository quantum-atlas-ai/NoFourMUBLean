import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row327

private def orth (j : Nat) : Nat := (if j < 328 then (if j = 240 then 0x9d844ffccbe1557578fceed19f80a13e9b1 else 0) else (if j < 393 then (if j = 328 then 0x9e411f6ccfee5a1538aeffd01f150e36155 else 0) else (if j = 393 then 0x65d6effc67323703927ff98df4ceff25275 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 225 then (if j < 94 then (if j < 56 then (if j < 19 then (if j < 12 then (if j < 9 then (if j = 6 then 0x803ff999b3ca9b45d1959862284a213be5b else 0) else (if j = 9 then 0x8000ca1e85a78f439a7be6ac7a2d1d005f5 else 0)) else (if j < 18 then (if j = 12 then 0x803ffa9d70bc1d45d1b198a438226738a0b else 0) else (if j = 18 then 0x80001962505a6546420cbb24671e5b399c7 else 0))) else (if j < 27 then (if j < 23 then (if j = 19 then 0x80057a9eb2a3cce38e67e3eefa2cf8005ff else 0) else (if j = 23 then 0x803ff9cd00b8e56262bcbddf1b61ca341a6 else 0)) else (if j < 36 then (if j = 27 then 0x8031f349607467eabed1dede87464c00680 else 0) else (if j < 44 then (if j = 36 then 0x80001a8a6a8154c54e50d5aa3889cd34d45 else 0) else (if j = 44 then 0x80047abea6a2cda35671e42f7a38ed005fd else 0))))) else (if j < 72 then (if j < 65 then (if j < 63 then (if j = 56 then 0x8030d3cd4d71252b4ed8d5dec72a5a00697 else 0) else (if j = 63 then 0x800017ee06975af6be44d7216906002d598 else 0)) else (if j < 66 then (if j = 65 then 0x800015ed4b98602892b4a6947a4eb353d8a else 0) else (if j < 69 then (if j = 66 then 0x800019ea5884d415d664cf67e8d1e93654e else 0) else (if j = 69 then 0x803be4be02fde02768fcfb5cafd1fa00459 else 0)))) else (if j < 79 then (if j < 75 then (if j = 72 then 0x803ff57daebce06a795cc7a3575a830d220 else 0) else (if j = 75 then 0x803ea392053e25bffdc5a019b83155d7528 else 0)) else (if j < 85 then (if j = 79 then 0x803ffd1d6b979ddb9c2cf7dff3862769d73 else 0) else (if j < 86 then (if j = 85 then 0x803ff606d20eb516aa78bfa7a95aeb3f04b else 0) else (if j = 86 then 0x803ff914b2b42963b2b7b65fbb15d6335c4 else 0)))))) else (if j < 156 then (if j < 136 then (if j < 104 then (if j < 99 then (if j = 94 then 0x803ff47d7fb5206c2d7dc52566feb105611 else 0) else (if j = 99 then 0x803a36315b7cf9e8257faf17c6e3ff3194b else 0)) else (if j < 120 then (if j = 104 then 0x803ff48e0cacdd1b1987c3e4f6f6b9141dc else 0) else (if j < 131 then (if j = 120 then 0x803ffb005eb521a50ab1b8625b598b2b1ec else 0) else (if j = 131 then 0x803ffdd539991e4a347ef82253923d6394b else 0)))) else (if j < 144 then (if j < 139 then (if j = 136 then 0x803d35d8e8893e399536ba1bf693ff11970 else 0) else (if j = 139 then 0x803ffced909a15cc3863fadbe3427f64577 else 0)) else (if j < 145 then (if j = 144 then 0x803b273562793af8b111af9646e7ff2c175 else 0) else (if j < 151 then (if j = 145 then 0x803ff721edd3a344e191a4225831b544a78 else 0) else (if j = 151 then 0x803ff5917dae9c4c0d9cc5e567b68103a17 else 0))))) else (if j < 189 then (if j < 166 then (if j < 162 then (if j = 156 then 0x80001ae2387f93e98972c9a54875736695c else 0) else (if j = 162 then 0x803e252d408bfb68e5579c997613ff37d95 else 0)) else (if j < 184 then (if j = 166 then 0x803ffb49555ad8255b96952f25a5d23ae95 else 0) else (if j < 187 then (if j = 184 then 0x803ff676d45a1777a2c9c9943b622f60110 else 0) else (if j = 187 then 0x80001869d98b58a6aeabc19fe9f6363ed4e else 0)))) else (if j < 199 then (if j < 195 then (if j = 189 then 0x803ffc3d5e9e163cf07cf99dd30e596897f else 0) else (if j = 195 then 0x8031c4795667a30ae306d29cc71e60006c2 else 0)) else (if j < 201 then (if j = 199 then 0x80001b82d9ad4781ee9ecf328ac4780266a else 0) else (if j < 208 then (if j = 201 then 0x800018f62ba45775523ce4654911c5131c6 else 0) else (if j = 208 then 0x803d3734ef76bed9811db0599703ff1c975 else 0))))))) else (if j < 301 then (if j < 270 then (if j < 248 then (if j < 238 then (if j < 236 then (if j = 225 then 0x803ff9d1bebb1918054f931cd88e593ee70 else 0) else (if j = 236 then 0x803ff642063dac2796cef19decf1852091a else 0)) else (if j < 239 then (if j = 238 then 0x803c28f0f650186827ffa43265599317b04 else 0) else (if j < 243 then (if j = 239 then 0x8000196a73a350749a78e8696a315f06dc2 else 0) else (if j = 243 then 0x803c74ac52ceb679917ec12e7e6401608f9 else 0)))) else (if j < 260 then (if j < 253 then (if j = 248 then 0x803d547f590d6b582a94c2ac5986e23b401 else 0) else (if j = 253 then 0x803ffcdd34aa5bbbd83af0e1a2be32675a5 else 0)) else (if j < 267 then (if j = 260 then 0x803ab6f1113d1eb957ffb0f23599550e726 else 0) else (if j < 268 then (if j = 267 then 0x803ff8351560e4c85af9df1d0b6dde448e9 else 0) else (if j = 268 then 0x803ff289b5b75fdbedd4c5a356def10ade3 else 0))))) else (if j < 283 then (if j < 272 then (if j < 271 then (if j = 270 then 0x803ff8edd4c2e1c459b493e547be0848e43 else 0) else (if j = 271 then 0x803ff40e30c09fd90d8ac6e096cac21f9ea else 0)) else (if j < 276 then (if j = 272 then 0x80001972a65827b4ddedbae9e6ea3e335b3 else 0) else (if j < 278 then (if j = 276 then 0x80001565069661998ecd9e8feacad95f97f else 0) else (if j = 278 then 0x803ff50b270270e75ea9c369e9cae23d00c else 0)))) else (if j < 286 then (if j < 284 then (if j = 283 then 0x800017d1fda0dc16e213d6dfb88e3d261b2 else 0) else (if j = 284 then 0x803ffabc77bddef40af2bb22fad98135dd8 else 0)) else (if j < 297 then (if j = 286 then 0x803ff7fee8d4cc85a993f4090ccb8819083 else 0) else (if j < 299 then (if j = 297 then 0x803ff36dfebf2209fd8c9d624632a43ca44 else 0) else (if j = 299 then 0x803bbecdc2471f56edbfffdd875e1d33169 else 0)))))) else (if j < 359 then (if j < 340 then (if j < 310 then (if j < 307 then (if j = 301 then 0x803c344a1ff8de764176ffda8f8e320203d else 0) else (if j = 307 then 0x803f74e740156fa64aa7b5eba952d252001 else 0)) else (if j < 321 then (if j = 310 then 0x803463d94c7422bb9adcd41de75a55006a6 else 0) else (if j < 337 then (if j = 321 then 0x803ff705c9456468a6f1cf5f0c1db43c128 else 0) else (if j = 337 then 0x803e967fff69dbb73134a33ef73d644992c else 0)))) else (if j < 354 then (if j < 351 then (if j = 340 then 0x800017ea038f5ac74a49d8213946053316b else 0) else (if j = 351 then 0x803ff9992a4d5e35ebde94b135358a342f4 else 0)) else (if j < 357 then (if j = 354 then 0x803ff6f52e5a2d4802d9be1dcb41646ad4c else 0) else (if j < 358 then (if j = 357 then 0x803ff42cd3d573588178a7e86ee42e7252b else 0) else (if j = 358 then 0x803d476bff5e1578f11c957d873d8f48d52 else 0))))) else (if j < 391 then (if j < 370 then (if j < 367 then (if j = 359 then 0x803ff71573ac1ecbf1309ca7d76a2425e7d else 0) else (if j = 367 then 0x803ff50264f219b72d2eea172f264f1547a else 0)) else (if j < 371 then (if j = 370 then 0x8000188a19a1d735d655a52508a98a50626 else 0) else (if j < 379 then (if j = 371 then 0x803e2ffe165099a43601f85657be364fd56 else 0) else (if j = 379 then 0x80001de622230d3aca54bba6fbfc0e8ad6a else 0)))) else (if j < 396 then (if j < 394 then (if j = 391 then 0x8036cdf9f81d9c180e50ffd97a25c343910 else 0) else (if j = 394 then 0x803ff76bd973d6a7d91e77fc56917b6859c else 0)) else (if j < 402 then (if j = 396 then 0x803ffcb17d981a3b687bc89f2316318c5c5 else 0) else (if j < 406 then (if j = 402 then 0x803ff76eb98dd22b5d3cc41ec4f203875aa else 0) else (if j = 406 then 0x80001606808a4b3b8a4267a51af51871e74 else 0))))))))

private theorem window0 : allNat 16 (fun d => checkPair 327 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 327 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 327 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 327 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 327 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 327 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 327 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 327 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 327 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 327 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 327 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 327 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 327 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 327 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 327 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 327 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 327 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 327 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 327 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 327 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 327 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 327 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 327 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 327 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 327 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 327 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 327. -/
theorem checked : Rows 327 328 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row327

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
