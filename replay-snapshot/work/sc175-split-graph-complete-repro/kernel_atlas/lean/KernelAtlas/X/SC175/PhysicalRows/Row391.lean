import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row391

private def orth (j : Nat) : Nat := (if j = 392 then 0x17c01f05739190a4da462fab338ef0752e8 else 0)
private def unbiased (j : Nat) : Nat := (if j < 221 then (if j < 106 then (if j < 37 then (if j < 15 then (if j < 10 then (if j < 8 then (if j = 1 then 0x803f5d46007f6f941cb2cc533007fe6f9df else 0) else (if j = 8 then 0x8000184a637f9b6779f98de4543ec15ce41 else 0)) else (if j < 14 then (if j = 10 then 0x800014be7996e4f86596682c72cb599a524 else 0) else (if j = 14 then 0x803ffb5ce2f4e53508de7167fa52a657126 else 0))) else (if j < 34 then (if j < 23 then (if j = 15 then 0x800018898868a2a91e43b05d90c7aa711c7 else 0) else (if j = 23 then 0x8000194a5e8f2265ed74ae2752cfc35011c else 0)) else (if j < 36 then (if j = 34 then 0x80001652298927e871856dedc303518853b else 0) else (if j = 36 then 0x803ff81b4e2ccbcc6e2346760456b9ccc85 else 0)))) else (if j < 86 then (if j < 49 then (if j < 43 then (if j = 37 then 0x8000157e619625e85975672cb2ff5a92536 else 0) else (if j = 43 then 0x803fca6f643fafb4f8ca65fff4fabb46d56 else 0)) else (if j < 85 then (if j = 49 then 0x803dcd2933483206959ed4def2ebff41501 else 0) else (if j = 85 then 0x80001599219568e93e4767da94276f75e69 else 0))) else (if j < 102 then (if j < 89 then (if j = 86 then 0x800018ca418f63963d88b02652cbb54d93e else 0) else (if j = 89 then 0x8000190a5f9255d696149925c45eac4fe40 else 0)) else (if j < 103 then (if j = 102 then 0x803d5d6103592fb685a5c9a082abff44118 else 0) else (if j = 103 then 0x8000194a42655b87524b8feaf0dad4901c8 else 0))))) else (if j < 174 then (if j < 135 then (if j < 120 then (if j < 119 then (if j = 106 then 0x800018865587993779fb91a40452c458a40 else 0) else (if j = 119 then 0x803e7d61f971f2042cbdd5121047ff6d1c7 else 0)) else (if j < 121 then (if j = 120 then 0x800018f6408ca136a993ad6592b7b755937 else 0) else (if j = 121 then 0x8000161e3895a37849a2732b02f72d91d54 else 0))) else (if j < 153 then (if j < 152 then (if j = 135 then 0x800015dd7891a4793e3671dbb5173b6fe3f else 0) else (if j = 152 then 0x8000193e475f15193e4e9bac80569a91dd4 else 0)) else (if j < 167 then (if j = 153 then 0x8000196a408019265a3e94e5c4baca4ca29 else 0) else (if j = 167 then 0x803ffcbce73cf38719f8da228387ff384af else 0)))) else (if j < 202 then (if j < 188 then (if j < 181 then (if j = 174 then 0x8000181a62851e17a1bba32552d3905bd6b else 0) else (if j = 181 then 0x800018ea3b64d6c8966894ecf096b88d1cd else 0)) else (if j < 198 then (if j = 188 then 0x803d7cc2088d30b288e7cf515007bf7f9f0 else 0) else (if j = 198 then 0x8000198625835b96a20c93e564e6c6571ff else 0))) else (if j < 214 then (if j < 203 then (if j = 202 then 0x803ffcfd8c5cf3b4c955db18f173f05ad4f else 0) else (if j = 203 then 0x803ff42279da0d7be1488ad6a9535e4b98c else 0)) else (if j < 215 then (if j = 214 then 0x803ff597445914bd116365b8619a49c591f else 0) else (if j = 215 then 0x800017018a86e728ae0074dd049b1f70657 else 0)))))) else (if j < 334 then (if j < 284 then (if j < 256 then (if j < 248 then (if j < 226 then (if j = 221 then 0x800019563068dcd78e278fa9a16ec192dc1 else 0) else (if j = 226 then 0x803e8cc08f346f98b64acfa7f4b7ff25c80 else 0)) else (if j < 250 then (if j = 248 then 0x80001571898764299e546e1c05374670234 else 0) else (if j = 250 then 0x803ff76cf1a5096fca19635d43eb72e14ae else 0))) else (if j < 270 then (if j < 258 then (if j = 256 then 0x800018e6486459184e4a8f2c3106ae931c5 else 0) else (if j = 258 then 0x803ffec26173ce8a709bf394d2b6025dac0 else 0)) else (if j < 278 then (if j = 270 then 0x803ffee4cbcb12835254feab12a2b74ecba else 0) else (if j = 278 then 0x8000153d638a66f9725a6a1b049f6972e4e else 0)))) else (if j < 311 then (if j < 300 then (if j < 285 then (if j = 284 then 0x800018b62f9620968d9fac6573139957d3d else 0) else (if j = 285 then 0x800014ca6298a578b1886debd2d75f9691e else 0)) else (if j < 307 then (if j = 300 then 0x800016761b88e5c899a375ac5313278cd48 else 0) else (if j = 307 then 0x800016318f8965c8ba376e9b060aea71a62 else 0))) else (if j < 322 then (if j < 320 then (if j = 311 then 0x800019726f87e0f6c557a8e642e3d44f530 else 0) else (if j = 320 then 0x8000162a289aa2c771dc7828d3131894168 else 0)) else (if j < 327 then (if j = 322 then 0x803f51bbe99099a3cedbb7bc90065b471e0 else 0) else (if j = 327 then 0x8036cffd97a25c343910df9f81d9c180e50 else 0))))) else (if j < 376 then (if j < 347 then (if j < 344 then (if j < 343 then (if j = 334 then 0x8000183685859967bdd3926493b6b95da53 else 0) else (if j = 343 then 0x8000191d716122696a45b25b60b7b1769c9 else 0)) else (if j < 346 then (if j = 344 then 0x803ff29ac53298f8fffd97e052c27644f63 else 0) else (if j = 346 then 0x800019295d67a1c8ea64a559934b1f7d5ec else 0))) else (if j < 362 then (if j < 349 then (if j = 347 then 0x800018c66d8797d6ca1593e5b43eaf5324d else 0) else (if j = 349 then 0x8000198a6d551638a6518d29a2ddfba11fb else 0)) else (if j < 364 then (if j = 362 then 0x80001939574fe6e96654ad97b31b077e609 else 0) else (if j = 364 then 0x803ffb21326720ff947662d922aa2ef463a else 0)))) else (if j < 384 then (if j < 380 then (if j < 378 then (if j = 376 then 0x800015525f926689394e5aa8e76654a1d54 else 0) else (if j = 378 then 0x8000193e4e86d8a6821e8ba277e1f05f247 else 0)) else (if j < 381 then (if j = 380 then 0x800018fe6189e1768d7f9d2445b30d5956a else 0) else (if j = 381 then 0x803ff899b437eac277fe611ff1ae638f373 else 0))) else (if j < 404 then (if j < 398 then (if j = 384 then 0x803ffc088df36684c50b66e9db2e7f53d2f else 0) else (if j = 398 then 0x80090dd23847516d68c661d5d32bff90612 else 0)) else (if j < 407 then (if j = 404 then 0x803ff591e1b08e7c4201725ec78e4a95dc6 else 0) else (if j = 407 then 0x8009c41aafd5618b7801849a020ea087f0c else 0)))))))

private theorem window0 : allNat 16 (fun d => checkPair 391 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 391 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 391 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 391 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 391 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 391 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 391 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 391 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 391 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 391 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 391 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 391 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 391 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 391 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 391 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 391 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 391 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 391 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 391 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 391 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 391 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 391 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 391 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 391 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 391 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 391 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 391. -/
theorem checked : Rows 391 392 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row391

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
