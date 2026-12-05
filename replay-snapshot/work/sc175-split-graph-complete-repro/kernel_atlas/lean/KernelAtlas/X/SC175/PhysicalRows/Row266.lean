import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row266

private def orth (j : Nat) : Nat := (if j < 182 then (if j < 71 then (if j < 46 then (if j < 12 then (if j < 7 then (if j = 6 then 0xebace2c87529daef90dffcf241d45f2cf8 else 0) else (if j = 7 then 0xf231364fe326fdd544c0007b85c77a651c9 else 0)) else (if j < 45 then (if j = 12 then 0x1a3bdf806a55557f1d42ffd9d43d00ea4ac else 0) else (if j = 45 then 0x64801613ee33970d78f23477e5bce4f3193 else 0))) else (if j < 62 then (if j < 57 then (if j = 46 then 0xe9f8443bdc40bff468fa1279a403c878175 else 0) else (if j = 57 then 0x6441b6488cffd11e3944475d9e38d9ed0ef else 0)) else (if j < 70 then (if j = 62 then 0x5bc01594c9f84c7e399b5458ae6d08ee0ca else 0) else (if j = 70 then 0x74c014d3f734540e153f3cb995451cf9124 else 0)))) else (if j < 157 then (if j < 118 then (if j < 83 then (if j = 71 then 0x5d41c54fff4e907d7112477684212cfd951 else 0) else (if j = 83 then 0x7080149b9f3a963527a44b357371427f762 else 0)) else (if j < 141 then (if j = 118 then 0x10faaf70b351d88ef0e6e19805eca7ffcd9 else 0) else (if j = 141 then 0xf3f095ffcd4a7cf1fd3d473ff353e249909 else 0))) else (if j < 172 then (if j < 168 then (if j = 157 then 0x5c0114d3a91955959bff39f3624550ab755 else 0) else (if j = 168 then 0x6a40149bcd3a51947fec37b4c31941823c7 else 0)) else (if j < 178 then (if j = 172 then 0x83c015b7a93dd33e851f37ffb4853bd3d7c else 0) else (if j < 180 then (if j = 178 then 0xfff20727f924fb33e4fe2d7dd53fe63e93e else 0) else (if j = 180 then 0x8f40134bab6411c4e3a0513b92ed815736b else 0)))))) else (if j < 291 then (if j < 236 then (if j < 224 then (if j < 193 then (if j = 182 then 0x84c0140fd25850d3a3d53bfad3cd2d59bdd else 0) else (if j = 193 then 0x72c01744d6f0157d34f542a24db8f5d2926 else 0)) else (if j < 225 then (if j = 224 then 0x7b005407ca46cd152bff3cf811b5a17f780 else 0) else (if j = 225 then 0x15f15dec885bdf7df918e08f353d3dffd00 else 0))) else (if j < 263 then (if j < 261 then (if j = 236 then 0xf469f797b22eba739125317ff4eb934495d else 0) else (if j = 261 then 0x4bc4c624b8f64f1dad895a58dd1ceeffcd6 else 0)) else (if j < 267 then (if j = 263 then 0x6200160c7ff5115e617d3797efb4e8e553b else 0) else (if j < 288 then (if j = 267 then 0xf479747fff2abeb4a92407be6543876e96a else 0) else (if j = 288 then 0x5a039553f44015dcb52d483195b509ffd51 else 0))))) else (if j < 322 then (if j < 312 then (if j < 292 then (if j = 291 then 0x73001694fcfb4d9dfd1a57e36c9123e3099 else 0) else (if j = 292 then 0x74c01403e048d06e51634f3b53e555ed10c else 0)) else (if j < 321 then (if j = 312 then 0x4145c614bde30d5d7dfe4dd11e090fffd28 else 0) else (if j = 321 then 0xf22e4753b028777485442b7ff5a7504757f else 0))) else (if j < 354 then (if j < 353 then (if j = 322 then 0x65801427da39957e9d394bfc6450fcecd49 else 0) else (if j = 353 then 0xf7b155f3e5337f43c0ee163ff40ba862d75 else 0)) else (if j < 373 then (if j = 354 then 0xf07844bfff38fb83f5392c3a54a7d16ecf6 else 0) else (if j < 406 then (if j = 373 then 0x93c023a3cd54d17437d441bff2756863b68 else 0) else (if j = 406 then 0x6c85f597ff51505c0950506ed5656afdd18 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 354 then (if j = 322 then 0x80001621bb9ce6872a186c1df99e426762b else 0) else (if j = 354 then 0x800017cd3f9a9c0796c07e9df919a478a5b else 0)) else (if j < 404 then (if j = 385 then 0x8000114369a409da3a8c6e61290e348c18f else 0) else (if j < 407 then (if j = 404 then 0x803ff9cd146a86ae76c84f2c26f70d645a6 else 0) else (if j = 407 then 0x803ff8ba75aba3a980153fa07ce5c8839eb else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 266 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 266 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 266 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 266 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 266 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 266 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 266 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 266 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 266 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 266 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 266 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 266 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 266 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 266 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 266 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 266 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 266 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 266 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 266 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 266 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 266 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 266 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 266 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 266 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 266 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 266 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 266. -/
theorem checked : Rows 266 267 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row266

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
