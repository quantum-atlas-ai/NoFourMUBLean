import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row401

private def orth (j : Nat) : Nat := (if j < 312 then (if j < 263 then (if j < 193 then (if j = 62 then 0x293634f978f40cc3ffaf38cbcf3d4952bff else 0) else (if j = 193 then 0x15b634fd52f84df2dff82dcd4ffd0c5cff7 else 0)) else (if j < 291 then (if j = 263 then 0x28f3a52578dd4f03ebe13fcc7ffd355c395 else 0) else (if j = 291 then 0x26f315c569f7cd44336730107de56257fff else 0))) else (if j < 397 then (if j < 392 then (if j = 312 then 0x31bc444d79f589c423fa4148effd584cbe4 else 0) else (if j = 392 then 0x2cad360904cdc7a72bff00a309f918ceefc else 0)) else (if j < 398 then (if j = 397 then 0x9cd4f2c97b7e64bf89ad53c018b6e2d4251 else 0) else (if j = 398 then 0x9de88cea782be41d7401b282e67bd45e61e else 0))))
private def unbiased (j : Nat) : Nat := (if j < 228 then (if j < 104 then (if j < 38 then (if j < 19 then (if j < 15 then (if j < 12 then (if j = 6 then 0x803ffa211cace5e242bb25480da1789c79a else 0) else (if j = 12 then 0x803ffa3c91b1e4c406cc25cd7d456294f8a else 0)) else (if j < 18 then (if j = 15 then 0x803ff987ee89d02658f2266e5869af7b6cc else 0) else (if j = 18 then 0x803957f6845fd7e6c6d17cc01cfa3983e86 else 0))) else (if j < 27 then (if j < 24 then (if j = 19 then 0x80374c01fe515394a35c03540866239e3ff else 0) else (if j = 24 then 0x8038774abd629ab69a957b001c66378fa84 else 0)) else (if j < 29 then (if j = 27 then 0x800964190597e7ea428832001b8acca82e8 else 0) else (if j < 33 then (if j = 29 then 0x803ff4e59cb11c3bf1a86653898e7d3e755 else 0) else (if j = 33 then 0x803ff7f8da6ca6d7ff09520a0dd556a62b4 else 0))))) else (if j < 55 then (if j < 44 then (if j < 42 then (if j = 38 then 0x8003e53d3a9ae359228f3c001c26999930a else 0) else (if j = 42 then 0x803ff5bdc8c11ef9d1626acd69b65a48f95 else 0)) else (if j < 47 then (if j = 44 then 0x80363b8e54591553ab260052488223b0bd5 else 0) else (if j = 47 then 0x802e985ea0b61486399a8d401caabb72a1b else 0))) else (if j < 80 then (if j < 56 then (if j = 55 then 0x80001789e2aedb16264873c9fb49f85f34c else 0) else (if j = 56 then 0x800ab3d8e996298a82912e801b92d1b0ece else 0)) else (if j < 86 then (if j = 80 then 0x803f2c02029d55ccb0019703d5ea44a4f16 else 0) else (if j < 93 then (if j = 86 then 0x803ffaa9bcba9f053d722606cad67c7f3cf else 0) else (if j = 93 then 0x800864a5189765f9ae9836c01c0ea5a2ef1 else 0)))))) else (if j < 174 then (if j < 130 then (if j < 118 then (if j < 111 then (if j = 104 then 0x803ca44693af495982aa83401c5e9747b26 else 0) else (if j = 111 then 0x803cbbe1dea2195c30018f48e59621a471e else 0)) else (if j < 120 then (if j = 118 then 0x803ff8ccddae2b1346b719475df995987b1 else 0) else (if j = 120 then 0x803ffc2192b6d8061d831b067acac27dfc2 else 0))) else (if j < 145 then (if j < 134 then (if j = 130 then 0x803ff759945b2c5662cd6aca7e0520926c4 else 0) else (if j = 134 then 0x803ff3be27bc20997593684b4956af51762 else 0)) else (if j < 159 then (if j = 145 then 0x803ff75983aff0b09ab81ac31d7dd8abb7f else 0) else (if j < 170 then (if j = 159 then 0x803a583e7469906806cf8e001c822e80678 else 0) else (if j = 170 then 0x8002663d908fdf287a9155c01c6274886fb else 0))))) else (if j < 199 then (if j < 183 then (if j < 182 then (if j = 174 then 0x803ffb15edac1866e55f26844b16a87c3c5 else 0) else (if j = 182 then 0x803ff5973f077185f6ab6492ac66d97916e else 0)) else (if j < 195 then (if j = 183 then 0x803ff529e655ed3776c972cb6e611182acb else 0) else (if j = 195 then 0x8007c46913986739ee852fc01ba2bfacae8 else 0))) else (if j < 213 then (if j < 205 then (if j = 199 then 0x803d1cfa186015a26b35005a875a20affa2 else 0) else (if j = 205 then 0x80383752bc67144802918b801bea368d26d else 0)) else (if j < 217 then (if j = 213 then 0x800015f5a9a1a077ea525c893aba408070c else 0) else (if j < 218 then (if j = 217 then 0x803ff76db84f2696df10594b4f013a86ad4 else 0) else (if j = 218 then 0x80363776f16a9766527f89801bb23e92e63 else 0))))))) else (if j < 296 then (if j < 270 then (if j < 250 then (if j < 238 then (if j < 233 then (if j = 228 then 0x80001515708f6669aa3d50c92a02879fea5 else 0) else (if j = 233 then 0x803ff5e8fdd42f9769654b9c2f246caa232 else 0)) else (if j < 244 then (if j = 238 then 0x80001731d9a059d6f6816d4b1bd5e66d30c else 0) else (if j = 244 then 0x803d4f5a4a38dec42e08e5801a5a235e238 else 0))) else (if j < 262 then (if j < 260 then (if j = 250 then 0x800018d1f6a899f751c159cc6c32847127f else 0) else (if j = 260 then 0x8000157d8e9363c92e405a0a1a0a69966b4 else 0)) else (if j < 264 then (if j = 262 then 0x803f3fba1b4e19b4b9f5f20019be1b5824d else 0) else (if j < 268 then (if j = 264 then 0x803ff67151b51c5bed7e6654f9c23b3af82 else 0) else (if j = 268 then 0x803bd35e48b94cd9c2c08dc01c0ea04a6fd else 0))))) else (if j < 277 then (if j < 273 then (if j < 272 then (if j = 270 then 0x803ff7f914b62aa1feed218d7c6195a8f52 else 0) else (if j = 272 then 0x8037174aea63db85ae937d801c423f93a6d else 0)) else (if j < 274 then (if j = 273 then 0x8001e57161996219127a40401be29996f12 else 0) else (if j = 274 then 0x800495855b9463090a8141801c12929b6f6 else 0))) else (if j < 288 then (if j < 280 then (if j = 277 then 0x803647be28e31db5652938887ffdafb2222 else 0) else (if j = 280 then 0x803ff565efb49ddb094673da17f6634571a else 0)) else (if j < 293 then (if j = 288 then 0x800019516189a369b9827b49da2a6d96e24 else 0) else (if j < 294 then (if j = 293 then 0x803edf82614e1433f248e2001a1a256be1d else 0) else (if j = 294 then 0x8000181a27a6d6857e727a4debf1a55334c else 0)))))) else (if j < 328 then (if j < 310 then (if j < 305 then (if j < 298 then (if j = 296 then 0x803ff68955636b6736f96f17cca4fe98a3f else 0) else (if j = 298 then 0x803906ce13f461c425433f4deffd5dba5e0 else 0)) else (if j < 309 then (if j = 305 then 0x80319826c8b89565a98e90001caab174e11 else 0) else (if j = 309 then 0x800018ae25a0d4c57e82818f7c298852328 else 0))) else (if j < 313 then (if j < 311 then (if j = 310 then 0x8007f37cc2a0ea1aae9020401b96d0b42f8 else 0) else (if j = 311 then 0x803ffb4dc9bb975745301fc40ad69e80bec else 0)) else (if j < 314 then (if j = 313 then 0x803ff889b65121673aff558a2e898685aca else 0) else (if j < 316 then (if j = 314 then 0x803e277ace6211c71ee993401c764186e39 else 0) else (if j = 316 then 0x800016e9ac911ed7d275695249ea4b82669 else 0))))) else (if j < 348 then (if j < 342 then (if j < 333 then (if j = 328 then 0x803ff95d0563a0d7732d464a7e298f9d2b3 else 0) else (if j = 333 then 0x800016a584a76938798552dadb0e7d7c9d6 else 0)) else (if j < 343 then (if j = 342 then 0x803ef6bdd0f7a814211b4312bffd06bc9d2 else 0) else (if j < 345 then (if j = 343 then 0x803f5a0fff7c8bb7a8e7276c38a9df73ac8 else 0) else (if j = 345 then 0x8000193258aed1e3f6869e1f5a41433f6c3 else 0)))) else (if j < 363 then (if j < 351 then (if j = 348 then 0x800018ae2e5cdd471e998ad656d5a595ac0 else 0) else (if j = 351 then 0x800017b5f1a699f5d27480555a49b4642d2 else 0)) else (if j < 380 then (if j = 363 then 0x803f65cd8d7dbd57615c700328b7ff60e5f else 0) else (if j < 382 then (if j = 380 then 0x803ff9920dc0db36294f3ad249163e8475e else 0) else (if j = 382 then 0x8000141d07a2e4f996b43f0b3a46aea3a84 else 0))))))))

private theorem window0 : allNat 16 (fun d => checkPair 401 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 401 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 401 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 401 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 401 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 401 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 401 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 401 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 401 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 401 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 401 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 401 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 401 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 401 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 401 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 401 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 401 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 401 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 401 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 401 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 401 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 401 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 401 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 401 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 401 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 401 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 401. -/
theorem checked : Rows 401 402 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row401

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
