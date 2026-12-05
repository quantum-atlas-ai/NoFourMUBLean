import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row406

private def orth (j : Nat) : Nat := (if j < 212 then (if j < 88 then (if j < 41 then (if j = 40 then 0xa42326f8fc39ee3caa5176118c2401e1283 else 0) else (if j < 67 then (if j = 41 then 0xa063e73cee3e2e6c06657591bc2001e0286 else 0) else (if j = 67 then 0x82c204f36452554f94dc52bff4d8d0df536 else 0))) else (if j < 115 then (if j = 88 then 0xa3e45770df422ffc163878535bd801dfa75 else 0) else (if j < 192 then (if j = 115 then 0xa624c74d2338f3cb4e187dd49bf801db256 else 0) else (if j = 192 then 0xa4a53709093c31bc3a1c74908c6c01e6672 else 0)))) else (if j < 266 then (if j < 220 then (if j = 212 then 0xb9e477c8ea2efc4b55d08052ac2401e6632 else 0) else (if j < 237 then (if j = 220 then 0x9e26165ce0466a6d26806e10ebfc01e66a1 else 0) else (if j = 237 then 0x9042553b2e4a170ffcec4dbfa5a8c9d3550 else 0))) else (if j < 402 then (if j < 350 then (if j = 266 then 0x9385f506ed5656afdd18597ff51505c0950 else 0) else (if j = 350 then 0xa0296570f551abdcfa6f6a506c3401e82a4 else 0)) else (if j < 405 then (if j = 402 then 0x934019b56b4423deed1ea80c13e2b1d11b2 else 0) else (if j = 405 then 0xbadbf30dbe5e72d36bffac15d54ce6b9ad4 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 215 then (if j < 123 then (if j < 85 then (if j < 38 then (if j < 20 then (if j < 19 then (if j = 8 then 0x803ff63ede70dad532d896e18bb01bd8525 else 0) else (if j = 19 then 0x803ff7152d5b911d7b30c69c493879f1895 else 0)) else (if j < 33 then (if j = 20 then 0x803b184ef77226c5f5468c1dcb6801ca1f0 else 0) else (if j < 35 then (if j = 33 then 0x8037d505c0e8e095021266da4ffca59adb1 else 0) else (if j = 35 then 0x803f838ed1888afbca8991ab694001cf974 else 0)))) else (if j < 63 then (if j < 39 then (if j = 38 then 0x800016de97829be9858a7de4db887bb9979 else 0) else (if j = 39 then 0x803b2826a46deb86255b9a9cfbb401bdde1 else 0)) else (if j < 69 then (if j = 63 then 0x8035e4e13766201e8a55c399c82801f1986 else 0) else (if j < 77 then (if j = 69 then 0x8005a91aa670582841c08d60aa0001bb652 else 0) else (if j = 77 then 0x800019517695d729022d985b6ad861a5e3b else 0))))) else (if j < 98 then (if j < 90 then (if j < 89 then (if j = 85 then 0x803a3ffd894da2d44e02f6df17c04e91daf else 0) else (if j = 89 then 0x803ff6f33f8b5455b62695df9a6c24e555b else 0)) else (if j < 93 then (if j = 90 then 0x800c29d2935a538892349ca2c7f001b1e9e else 0) else (if j < 97 then (if j = 93 then 0x800018e64a6d56490a229b62da1035a1229 else 0) else (if j = 97 then 0x80001625d87c1e2b1a0677dd6b14d9b31e1 else 0)))) else (if j < 106 then (if j < 101 then (if j = 98 then 0x80387765849920baa98a836fd8fc01a2e2b else 0) else (if j = 101 then 0x8038f6c2a769ee25c9ae98dcfb1001cbdda else 0)) else (if j < 108 then (if j = 106 then 0x803ff5f3128213f69287a0a10b1c05d554e else 0) else (if j < 119 then (if j = 108 then 0x803ffb3d9853d88ba1da5b70fa189684a56 else 0) else (if j = 119 then 0x803165ddaf806bfb793d71986bd801d2a73 else 0)))))) else (if j < 171 then (if j < 143 then (if j < 130 then (if j < 126 then (if j = 123 then 0x800ea9ba9b5cd4b85a229be1987801b4689 else 0) else (if j = 126 then 0x803a83fa44e563e611667e58bfbc019be1c else 0)) else (if j < 135 then (if j = 130 then 0x8039e4d217e82483bdde71171ffc3aaa5e8 else 0) else (if j < 140 then (if j = 135 then 0x803efffe0e4e17d43e2ffe1978906ea913b else 0) else (if j = 140 then 0x8039b74abd792c755571981c2b3801ca9e4 else 0)))) else (if j < 155 then (if j < 153 then (if j = 143 then 0x803ff9c9cc34600bca00666bda806b88a7d else 0) else (if j = 153 then 0x803ff6872c5a9b957ab391e32b1406ea912 else 0)) else (if j < 169 then (if j = 155 then 0x800017a5a2871bf9ce2784dceaec9baae1d else 0) else (if j < 170 then (if j = 169 then 0x80001859bb7ce0da29a59bdc3a0cffa01cb else 0) else (if j = 170 then 0x8000186a867097990de19762ca8c37b0dda else 0))))) else (if j < 195 then (if j < 185 then (if j < 183 then (if j = 171 then 0x800958c2b17358079dec8c5faa1801bb263 else 0) else (if j = 183 then 0x803a334236eda4c549a581d7bf9c01a4605 else 0)) else (if j < 188 then (if j = 185 then 0x8002b832c380989795c1829ebadc01c3646 else 0) else (if j < 191 then (if j = 188 then 0x803175cd9a912b6b352d7419eb5001c5ea7 else 0) else (if j = 191 then 0x800018b1a391d7d9860c935b1ab88dada12 else 0)))) else (if j < 201 then (if j < 198 then (if j = 195 then 0x800016f299815c79b1737a25ab507dbb97e else 0) else (if j = 198 then 0x803ff7132d7d9da48e1a8261bab039ec147 else 0)) else (if j < 202 then (if j = 201 then 0x8033c585356ee22dda16bf99a7f001ea1c2 else 0) else (if j < 210 then (if j = 202 then 0x8030d60d9081ad9b3d3f76598b8801cf270 else 0) else (if j = 210 then 0x803b526a8479186a4ae88daa093401d358f else 0))))))) else (if j < 324 then (if j < 278 then (if j < 242 then (if j < 227 then (if j < 216 then (if j = 215 then 0x803f4f69ed42e133d227ffdba8244e9e178 else 0) else (if j = 216 then 0x803a272590a9de99e19f7deca93001a6e57 else 0)) else (if j < 230 then (if j = 227 then 0x803ba70ecb77ea953d9b979dcad401cbde1 else 0) else (if j < 240 then (if j = 230 then 0x803ab3d28698530a3a678baba9b001cd974 else 0) else (if j = 240 then 0x8039a54a16dce234d9cc6c989ffc5a9f5ef else 0)))) else (if j < 257 then (if j < 248 then (if j = 242 then 0x803a0732ac6def6651469a1b8bbc01c41df else 0) else (if j = 248 then 0x803d4ffe1c3557a5224dee19b98882ac518 else 0)) else (if j < 273 then (if j = 257 then 0x8036f689bd89206a2dec862d19cc01a560e else 0) else (if j < 274 then (if j = 273 then 0x800015aee09860d974eb6a256c74b8d2ce3 else 0) else (if j = 274 then 0x8000186e8f7117792dcf93a26a6c3bb55e1 else 0))))) else (if j < 301 then (if j < 286 then (if j < 283 then (if j = 278 then 0x803a7ffdd83c9f247229ee9c48b867a1967 else 0) else (if j = 283 then 0x8034e511117521fdea3ec3d907c401ed5b9 else 0)) else (if j < 290 then (if j = 286 then 0x800e9a42875012489e5ea523373c01ad6b4 else 0) else (if j < 296 then (if j = 290 then 0x803f1326e7914d0b765e956bb99401cb55d else 0) else (if j = 296 then 0x803ca425deffe2c431e26d575ffcbb979be else 0)))) else (if j < 310 then (if j < 307 then (if j = 301 then 0x8006a9229c6855d8560893a228fc01b527a else 0) else (if j = 307 then 0x803f2ffe143fde42b65df917e820b0a9541 else 0)) else (if j < 315 then (if j = 310 then 0x800016467488de99a58671a66b6cceb016c else 0) else (if j < 317 then (if j = 315 then 0x803e2c4777221396522329fb3d1801666c6 else 0) else (if j = 317 then 0x803ff545aeb6df2b3169782cd6ed1e8de43 else 0)))))) else (if j < 355 then (if j < 344 then (if j < 332 then (if j < 327 then (if j = 324 then 0x8006eae261a0d73635639ea06d0401d8cdb else 0) else (if j = 327 then 0x8000167a51af51871e74606808a4b3b8a42 else 0)) else (if j < 334 then (if j = 332 then 0x803ab5596083ad5d591266153bcc01e668a else 0) else (if j < 340 then (if j = 334 then 0x803ff732f884d355da7f9e1f0b8c03d9d4b else 0) else (if j = 340 then 0x803664fd27665f6dea92c29a887401ed97a else 0)))) else (if j < 347 then (if j < 345 then (if j = 344 then 0x803ff10eca76170b2ee09327b83895c5d80 else 0) else (if j = 345 then 0x802adbda6c92168425e5cdd8796801cb9b9 else 0)) else (if j < 353 then (if j = 347 then 0x803ff73b0b72160566a5991f7b0031e0d30 else 0) else (if j < 354 then (if j = 353 then 0x80001bb27e8ecdf59219b126ba542287dfb else 0) else (if j = 354 then 0x80001a9e6d8e8fe60e31aee56a184a87203 else 0))))) else (if j < 378 then (if j < 367 then (if j < 360 then (if j = 355 then 0x803ff8798441d6a853da55a01a14b3747a1 else 0) else (if j = 360 then 0x803ff632eb675fc512ac85a24a00f0cc127 else 0)) else (if j < 368 then (if j = 367 then 0x8000192ac960d3e8e5f296a0b81049b3282 else 0) else (if j < 370 then (if j = 368 then 0x800019debf4e511966279be3563870aaeb2 else 0) else (if j = 370 then 0x803ff579076d9c6e9a7ac71846cc95f0556 else 0)))) else (if j < 385 then (if j < 379 then (if j = 378 then 0x803ff7bb28789a24ba38831d991137d6d46 else 0) else (if j = 379 then 0x803ff68dd65da56eb50e5b55fb2cb8ed5fc else 0)) else (if j < 386 then (if j = 385 then 0x80001906bd4f11ea062696a5254ce3a1a97 else 0) else (if j < 387 then (if j = 386 then 0x800778182cb9a5bb1dc586116e5801d49e9 else 0) else (if j = 387 then 0x803d36d1097a5cb717ca7320b9481171fff else 0))))))))

private theorem window0 : allNat 16 (fun d => checkPair 406 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 406 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 406 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 406 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 406 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 406 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 406 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 406 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 406 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 406 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 406 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 406 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 406 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 406 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 406 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 406 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 406 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 406 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 406 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 406 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 406 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 406 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 406 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 406 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 406 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 406 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 406. -/
theorem checked : Rows 406 407 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row406

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
