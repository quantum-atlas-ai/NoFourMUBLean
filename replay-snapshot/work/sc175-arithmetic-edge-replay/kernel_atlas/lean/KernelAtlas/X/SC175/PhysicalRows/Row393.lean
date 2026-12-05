import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row393

private def orth (j : Nat) : Nat := (if j < 370 then (if j < 327 then (if j = 4 then 0x894013fd67f14cf5e78d48d20e416d3abd4 else 0) else (if j = 327 then 0x9a56ef98df4ceff25275ffc67323703927f else 0)) else (if j < 407 then (if j = 370 then 0x5576d556ba83001fc5f48b62f6a7595c133 else 0) else (if j = 407 then 0x309672651ba6f44fe8736cc01837f3d64f3 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 209 then (if j < 142 then (if j < 83 then (if j < 41 then (if j < 24 then (if j < 20 then (if j = 13 then 0x8002d8f67cb55334422fe061469ac9005fb else 0) else (if j = 20 then 0x803f2a03ff84cd1678ff7cf463d34b41d80 else 0)) else (if j < 33 then (if j = 24 then 0x803ff549fabf9bfa0577ad99f4b7752b65d else 0) else (if j = 33 then 0x803caa95aeb45b9575c59a1af5b7ff29dd5 else 0))) else (if j < 62 then (if j < 47 then (if j = 41 then 0x80348946b5c14cf5fda6ba861a73ff45d03 else 0) else (if j = 47 then 0x803ffc41fc4bd3345f7b5ba1b357ad4a2cd else 0)) else (if j < 68 then (if j = 62 then 0x803c753f0e262fe64e7bbce2b6ffff43c15 else 0) else (if j < 82 then (if j = 68 then 0x8000165dbaa92227b1feb61434ff83509e1 else 0) else (if j = 82 then 0x80001579ac99e4e911fca7527513906c9b6 else 0))))) else (if j < 113 then (if j < 103 then (if j < 91 then (if j = 83 then 0x803ffca995a159fc4c0ae15830c75774d9d else 0) else (if j = 91 then 0x800016614689e1984acfa10d9847e156557 else 0)) else (if j < 107 then (if j = 103 then 0x803ff75f305d1675aeb3c1cc19532e6f8f9 else 0) else (if j = 107 then 0x800015412e9662f92ab08e4b47dbe86619d else 0))) else (if j < 116 then (if j < 114 then (if j = 113 then 0x803ff5a5d7522b373ef7d0d409fae735d41 else 0) else (if j = 114 then 0x800018922f84d7c71a58c3dda6f74238537 else 0)) else (if j < 126 then (if j = 116 then 0x803ff91512695ec7db22b41398db654c52a else 0) else (if j < 140 then (if j = 126 then 0x803ff8d201c4dc27591f9e92a563d333a62 else 0) else (if j = 140 then 0x803ff8f3c781d1067947893754130e43947 else 0)))))) else (if j < 179 then (if j < 157 then (if j < 152 then (if j < 145 then (if j = 142 then 0x800016f99a881c9812bbb551182bb94693d else 0) else (if j = 145 then 0x800014ee7167ea689de77d9c95ab7a7518a else 0)) else (if j < 156 then (if j = 152 then 0x803ff726656e4c195b03d39378d72c4ecdf else 0) else (if j = 156 then 0x803ff841a3601eb74b0fbc9479577831137 else 0))) else (if j < 161 then (if j < 159 then (if j = 157 then 0x803ffdf5819b9d4a4430e499e1bf735fd6f else 0) else (if j = 159 then 0x803ff5a181a8db9cd586ad60e49b8119631 else 0)) else (if j < 167 then (if j = 161 then 0x803ff70179632a36e6dfd711e87b3542529 else 0) else (if j < 175 then (if j = 167 then 0x803ff5108fdbb298617fc9e08abe685406b else 0) else (if j = 175 then 0x800016ba0ea45b76ee41be99c62b253d9c5 else 0))))) else (if j < 188 then (if j < 181 then (if j < 180 then (if j = 179 then 0x800017f232ad5785ba37cfdd6666f4209dd else 0) else (if j = 180 then 0x803ffb3de6a053dd6833e253806f6f835a9 else 0)) else (if j < 183 then (if j = 181 then 0x803ff78ecf6c0b7846d6d6902883325f8d4 else 0) else (if j = 183 then 0x803ff70a09cb21960170b3d4951fc12d62b else 0))) else (if j < 194 then (if j < 193 then (if j = 188 then 0x803bf6fdfdffe17415299189ed02f88f4a7 else 0) else (if j = 193 then 0x803c3746a31ff3f5a664b19ff65bff5205d else 0)) else (if j < 205 then (if j = 194 then 0x803ff77a8d4d9737eaf2bd4fd9bb265d106 else 0) else (if j < 206 then (if j = 205 then 0x803ff36dc4bedb2b89d3b0daa43fab24a48 else 0) else (if j = 206 then 0x8035d3956073225b7aebe896149b6c0066a else 0))))))) else (if j < 315 then (if j < 259 then (if j < 227 then (if j < 223 then (if j < 218 then (if j = 209 then 0x803ff8452e631fa7a752afd3f9b7613f537 else 0) else (if j = 218 then 0x803ff2823bbd1e1a25c7a9da9417bb36219 else 0)) else (if j < 224 then (if j = 223 then 0x8000199a357a1686667cd41e27a34829cf7 else 0) else (if j = 224 then 0x803ffcd195a551ac6070e11650939470d9b else 0))) else (if j < 234 then (if j < 233 then (if j = 227 then 0x803f891bff868c45c16c7df6d3fb124d158 else 0) else (if j = 233 then 0x803a936169641e8c632fdcd5a43f51006d2 else 0)) else (if j < 242 then (if j = 234 then 0x80001785f5b25c865606c6d9658b3730df2 else 0) else (if j < 256 then (if j = 242 then 0x803fa88fff5f145879008fbb8542de2f51f else 0) else (if j = 256 then 0x803ff643086813a75eb8c5cdd90b2d690f9 else 0))))) else (if j < 282 then (if j < 271 then (if j < 261 then (if j = 259 then 0x803ffa492fab2393029ac75037aff31959e else 0) else (if j = 261 then 0x803e457f1d0dafe7ae65bce37733ff36432 else 0)) else (if j < 281 then (if j = 271 then 0x8000192e5a5c66f59a15b0a3f57ae93d1c5 else 0) else (if j = 281 then 0x800017a5d1845cc7668fb31767936c4894c else 0))) else (if j < 296 then (if j < 291 then (if j = 282 then 0x803ff57601566497c310ca14da47261fd55 else 0) else (if j = 291 then 0x803e66eade0572b6728bb4a1475bff4b01a else 0)) else (if j < 299 then (if j = 296 then 0x803ff925b1bce26539a0839e564ef34fe48 else 0) else (if j < 312 then (if j = 299 then 0x8000186e2aa89af76591addd77d37347cec else 0) else (if j = 312 then 0x803e451b5418ec07be54b9668703ff33028 else 0)))))) else (if j < 368 then (if j < 329 then (if j < 326 then (if j < 324 then (if j = 315 then 0x803ffbc5734915b4b3f150a7d3d30143f3d else 0) else (if j = 324 then 0x8000196a75afd213a268b8e828898329e4f else 0)) else (if j < 328 then (if j = 326 then 0x8037992f03c109f545bdb8026aa7ff50d0f else 0) else (if j = 328 then 0x803c8b5d6fb857c7099a87d7c627ff31219 else 0))) else (if j < 335 then (if j < 331 then (if j = 329 then 0x800014ed4091639946b67bcbf8637a7f5c2 else 0) else (if j = 331 then 0x803ff335886ada9b0795c7140413270d744 else 0)) else (if j < 348 then (if j = 335 then 0x803ff7c1666fe6c62af5c9d2885f3f45147 else 0) else (if j < 349 then (if j = 348 then 0x800ac43e4859f009e1ca83955657ff545b8 else 0) else (if j = 349 then 0x803ff73abb6491d752f4b0d1ba4eab6ed2a else 0))))) else (if j < 392 then (if j < 385 then (if j < 383 then (if j = 368 then 0x802987315d4322db76c1b54d58ebff5a0b5 else 0) else (if j = 383 then 0x8000149d3997e4492eb2630e7922e796206 else 0)) else (if j < 387 then (if j = 385 then 0x8000167d8c9914e9daac9b8bc96a3f7fe3e else 0) else (if j = 387 then 0x803ff639576b69c70f10a8d7ba122967d95 else 0))) else (if j < 395 then (if j < 394 then (if j = 392 then 0x800018ed5645a3599abe8f14547250a1a8d else 0) else (if j = 394 then 0x80001a1e97714e683a28d7184612575b9d7 else 0)) else (if j < 399 then (if j = 395 then 0x803ff97873afe5d4fed49919d7cee545611 else 0) else (if j < 405 then (if j = 399 then 0x803e3f3224449aa4d220ffd346d6ac4c13c else 0) else (if j = 405 then 0x8039644916ed109473ffefd1d4b7f945ce7 else 0))))))))

private theorem window0 : allNat 16 (fun d => checkPair 393 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 393 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 393 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 393 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 393 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 393 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 393 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 393 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 393 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 393 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 393 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 393 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 393 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 393 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 393 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 393 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 393 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 393 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 393 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 393 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 393 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 393 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 393 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 393 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 393 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 393 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 393. -/
theorem checked : Rows 393 394 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row393

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
