import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row386

private def orth (j : Nat) : Nat := (if j < 198 then (if j < 106 then (if j < 89 then (if j = 10 then 0xcfb4660f1a43519fdd47453ff53150c7933 else 0) else (if j = 89 then 0x74fff4ecdafa8dcf15613f962fa526ed8da else 0)) else (if j < 121 then (if j = 106 then 0x76fcd4e4e5ffcd6e55784c584eb123f40ad else 0) else (if j = 121 then 0xe7b955dfc13bcdaffd0138fe04d129f7104 else 0))) else (if j < 324 then (if j < 300 then (if j = 198 then 0x7bbee58d42ffd00ea8b241203ed531de89a else 0) else (if j = 300 then 0xea79356fcf25533ffd0e3abe95aceefd4e0 else 0)) else (if j < 334 then (if j = 324 then 0x3c6f6fa5f504bad271c76d97699bff718aa else 0) else (if j = 334 then 0x737fc508ceffcdce2d8a50943ebd1bfc0c1 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 227 then (if j < 117 then (if j < 61 then (if j < 35 then (if j < 25 then (if j = 3 then 0x80001915949ae3085d767f936b46628e163 else 0) else (if j = 25 then 0x803ff9318b42246bc5ea3658cc22d38c58f else 0)) else (if j < 52 then (if j = 35 then 0x803ff5c5f199179b45ef5c59f9c21195619 else 0) else (if j < 59 then (if j = 52 then 0x8000181da47f6279bdc282923a824fa0164 else 0) else (if j = 59 then 0x803ff9cf1070e116b4fc6a8e0bf1a2ba5ef else 0)))) else (if j < 92 then (if j < 64 then (if j = 61 then 0x803ff872ff1fad0c248f38161cae21bc583 else 0) else (if j < 75 then (if j = 64 then 0x8000166ab69e5fb7396d5c4f2c0a02a0618 else 0) else (if j = 75 then 0x803ff73b0860aef71cf2768becd942c31e4 else 0))) else (if j < 95 then (if j = 92 then 0x800017466a701c29c5d26d96fa1204981f3 else 0) else (if j < 101 then (if j = 95 then 0x8000165a4394648861766354cb1e4689df3 else 0) else (if j = 101 then 0x800015ede6936725da6a4e582aeaa77a9fa else 0))))) else (if j < 163 then (if j < 140 then (if j < 124 then (if j = 117 then 0x803ff77eac556d6611c67a8efbb165c6dba else 0) else (if j < 138 then (if j = 124 then 0x803ff5530f6ceec5bd8f750d6bb136da9cb else 0) else (if j = 138 then 0x800015d5ef7a9ddb32096451cb41f2a9deb else 0))) else (if j < 143 then (if j = 140 then 0x8000167e3694e285b64251dbaace6879dfe else 0) else (if j < 149 then (if j = 143 then 0x803fc8eedd006c9bcd2b3dd7bcb22cbdd3f else 0) else (if j = 149 then 0x803ff8519ca1dcaa955a595f1949c89ce1e else 0)))) else (if j < 200 then (if j < 173 then (if j = 163 then 0x803ffac55368198b0a02301c1b73028d56c else 0) else (if j < 176 then (if j = 173 then 0x8000183d818f1949d62b76502b41c4a79f2 else 0) else (if j = 176 then 0x800016b28f94a208254a5fd26bbe1096203 else 0))) else (if j < 207 then (if j = 200 then 0x803ff636de63aba53a0072100af154db9bb else 0) else (if j < 210 then (if j = 207 then 0x80001951baa06028b9427d533baa508b571 else 0) else (if j = 210 then 0x803ff5f968749e2c92426a62a989de8d9b8 else 0)))))) else (if j < 333 then (if j < 293 then (if j < 245 then (if j < 232 then (if j = 227 then 0x8000165dff98e395be5e50594b066d7b611 else 0) else (if j < 244 then (if j = 232 then 0x803ab736a056726162bd62401b2ed29aa6f else 0) else (if j = 244 then 0x803f58225b3c75916af94cc01c22ea8d6a6 else 0))) else (if j < 247 then (if j = 245 then 0x803ffaf9e64add7a69c033d6eba7078e99a else 0) else (if j < 251 then (if j = 247 then 0x803ff8371b7068f4d155700cebb967d15d8 else 0) else (if j = 251 then 0x803ff79e8460e384baab4f143c7e32cd4fb else 0)))) else (if j < 316 then (if j < 296 then (if j = 293 then 0x803ff6865a5dab417f7c61c29acaed85e98 else 0) else (if j < 305 then (if j = 296 then 0x800018265a711cc75239881b4b25ec73da8 else 0) else (if j = 305 then 0x8000189af67157f7bdb07252da497cada47 else 0))) else (if j < 317 then (if j = 316 then 0x803c56cfff991704097766762662b75f53a else 0) else (if j < 323 then (if j = 317 then 0x803ff45686c34e2b819759584aae19bc961 else 0) else (if j = 323 then 0x80001742af84dac88d9f6852bab5e2a3219 else 0))))) else (if j < 356 then (if j < 344 then (if j < 336 then (if j = 333 then 0x803ffc195b6b183af1b43b2808b6e0761ae else 0) else (if j < 343 then (if j = 336 then 0x803ffa6dfe1fdfac0deb3419bb76de84dc7 else 0) else (if j = 343 then 0x800017d1d88a18ca31f478d0faf1e0a31e5 else 0))) else (if j < 353 then (if j = 344 then 0x803ff3bdd17d5edcca2c74e587cdee7ca03 else 0) else (if j < 354 then (if j = 353 then 0x803f66020ef89d9429ac4913fffdd07e9d4 else 0) else (if j = 354 then 0x803c65a9a0ffdd23c2354615afe1e37e5ba else 0)))) else (if j < 404 then (if j < 375 then (if j = 356 then 0x8000184dd683204a09848352da663f99d89 else 0) else (if j < 383 then (if j = 375 then 0x803e9605025b5a5fea71a7ced71e1cffc92 else 0) else (if j = 383 then 0x803f96014341a6effdcb440b7ca8f5fee1e else 0))) else (if j < 405 then (if j = 404 then 0x8000186a4b775048ae8fa65e990dd375993 else 0) else (if j < 406 then (if j = 405 then 0x800014bcfb97244a3ea74a0ff952cdab20c else 0) else (if j = 406 then 0x8007786116e5801d49e98182cb9a5bb1dc5 else 0)))))))

private theorem window0 : allNat 16 (fun d => checkPair 386 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 386 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 386 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 386 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 386 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 386 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 386 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 386 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 386 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 386 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 386 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 386 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 386 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 386 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 386 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 386 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 386 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 386 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 386 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 386 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 386 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 386 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 386 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 386 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 386 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 386 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 386. -/
theorem checked : Rows 386 387 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row386

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
