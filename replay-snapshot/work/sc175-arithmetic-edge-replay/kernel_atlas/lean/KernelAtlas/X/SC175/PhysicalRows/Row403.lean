import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row403

private def orth (j : Nat) : Nat := (if j < 130 then (if j < 49 then (if j < 35 then (if j = 16 then 0x32754473ff4755ac4d5a5a34e53111f9109 else 0) else (if j = 35 then 0xb6bd2bbff3b0ec62bf2457e920ce86c7e6 else 0)) else (if j < 102 then (if j = 49 then 0x9f199b42ef89db84ad3769bcdbdd2600670 else 0) else (if j < 109 then (if j = 102 then 0x99955c0af4851934d52f69be0b913400661 else 0) else (if j = 109 then 0x2235f47fff2ed52e194f4cfc5530dcf6109 else 0)))) else (if j < 296 then (if j < 167 then (if j = 130 then 0xa2530bad30bad15ab53899bd8c95920050a else 0) else (if j < 226 then (if j = 167 then 0xa95b5c26d8829ed3a93f727c9bbd310064c else 0) else (if j = 226 then 0xad19ddd6b46b1d34dd217c7c2ae1690062b else 0))) else (if j < 332 then (if j = 296 then 0xb95a6c78c88ae209cd5cacebbc11fc00591 else 0) else (if j < 397 then (if j = 332 then 0x8e5148af4fa8d7b291c35e3e4cdcdf0068d else 0) else (if j = 397 then 0xc55e645555e19249429cc3188a228100663 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 191 then (if j < 96 then (if j < 52 then (if j < 23 then (if j < 14 then (if j < 3 then (if j = 0 then 0x803fd20ed19d0f1b7a69cd7ff6097c32506 else 0) else (if j = 3 then 0x803d067d4b9f5ccbc5dda37ff65184181fd else 0)) else (if j < 15 then (if j = 14 then 0x80001882b0735fb701a99270a86dea325df else 0) else (if j = 15 then 0x803ffb554162609acda569fc89e1c00ce27 else 0))) else (if j < 30 then (if j < 28 then (if j = 23 then 0x803c48812d7290f76bff692ef88529183c4 else 0) else (if j = 28 then 0x803ff63533a81b3b2623a53f86719309e1e else 0)) else (if j < 41 then (if j = 30 then 0x803ca68928903ff8bcc892afc5d37415d7b else 0) else (if j < 48 then (if j = 41 then 0x8035fc0f284dd57605c643bffb456f0ba85 else 0) else (if j = 48 then 0x803ff6c6f47091d71ab6cfb6e9ad473bcb3 else 0))))) else (if j < 75 then (if j < 58 then (if j < 55 then (if j = 52 then 0x803e253540989e9bee2ba4fff671af0d9ed else 0) else (if j = 55 then 0x8000166a1c71a26a1dd69d76c8719a275cb else 0)) else (if j < 59 then (if j = 58 then 0x80001812855ce306fe1495eeb815cd30a2a else 0) else (if j < 61 then (if j = 59 then 0x803ffcbae747db1b544572faab6c254726e else 0) else (if j = 61 then 0x803ff682f975ab67c8e99a316ca0214d204 else 0)))) else (if j < 86 then (if j < 82 then (if j = 75 then 0x803ff9ceef27a64c049b5f7abc70703ae61 else 0) else (if j = 82 then 0x801f66457572e62a6235733deb6d5700623 else 0)) else (if j < 87 then (if j = 86 then 0x803e4878de6f9487ffff68f0e8e8fa0c7ea else 0) else (if j < 91 then (if j = 87 then 0x803fda196556de2c69bd6a3ffa357f0fa0f else 0) else (if j = 91 then 0x8000160e086e215af9ea75b98b1d721d1e5 else 0)))))) else (if j < 138 then (if j < 114 then (if j < 107 then (if j < 97 then (if j = 96 then 0x803f96acf388bff8c90f94b0064ba80cd41 else 0) else (if j = 97 then 0x8000161697809f873e1b8c3288e5bf26e15 else 0)) else (if j < 110 then (if j = 107 then 0x800012be409c2bdb610c313d4de1e531945 else 0) else (if j < 112 then (if j = 110 then 0x8005b37a0c83279c01904ebffcb194161b0 else 0) else (if j = 112 then 0x803328536686574531ad747ff86a1c151a5 else 0)))) else (if j < 125 then (if j < 120 then (if j = 114 then 0x8000143e3a86677b05664efb8c7d9e3198b else 0) else (if j = 120 then 0x803f0950cc6e502897ff5bf3b93128033d5 else 0)) else (if j < 127 then (if j = 125 then 0x803eb83cb48bbff7852f88eec7038f1a937 else 0) else (if j < 129 then (if j = 127 then 0x8000177e2f49dcdb7e1ebd3e2641431c1e6 else 0) else (if j = 129 then 0x803ff6cad76194e7deabc538f9fd43360c4 else 0))))) else (if j < 166 then (if j < 143 then (if j < 142 then (if j = 138 then 0x803ffaa56c4320eba5e76afcca459905e48 else 0) else (if j = 142 then 0x800015ca0a6e5f8b2e0878797ae55f215ea else 0)) else (if j < 146 then (if j = 143 then 0x803ff6e2b56eeca7014eacb2dbf035429e6 else 0) else (if j < 147 then (if j = 146 then 0x803ff5f2f57ba8d64982a032eadc3c5cded else 0) else (if j = 147 then 0x803f839ee899877c0a52cc7ff5d5c325d00 else 0)))) else (if j < 174 then (if j < 173 then (if j = 166 then 0x800018d2564052aafe8cd3fb9460e434e29 else 0) else (if j = 173 then 0x803f5bbd1362dc3bc1be5afff9ddc90ee1c else 0)) else (if j < 177 then (if j = 174 then 0x803f88b9285cceb937ff5931099d2006feb else 0) else (if j < 186 then (if j = 177 then 0x800016fe8e8e1dc6460f81324979862f636 else 0) else (if j = 186 then 0x80337813659216049dc6793ff7da29169a4 else 0))))))) else (if j < 294 then (if j < 233 then (if j < 216 then (if j < 207 then (if j < 204 then (if j = 191 then 0x8000179aea82d817a9bb9933282d6d3262a else 0) else (if j = 204 then 0x8000184ead6ea02745b39031d8d9cd2d1ed else 0)) else (if j < 208 then (if j = 207 then 0x803ff62160c119cb6d9ea17fb5a19611a3c else 0) else (if j < 213 then (if j = 208 then 0x802f983dac622926fe6d9b34eb114800639 else 0) else (if j = 213 then 0x80001552237b64b9fdd393f68911b9209ca else 0)))) else (if j < 223 then (if j < 220 then (if j = 216 then 0x803ff80b227491774222c63758dd4147cdc else 0) else (if j = 220 then 0x80390ae36d421585b20f44bffbdd4d06293 else 0)) else (if j < 228 then (if j = 223 then 0x80001761f6655daa2a3a8e34b9e95029e0c else 0) else (if j < 229 then (if j = 228 then 0x80009656085c20cb9603b2bff72981071d0 else 0) else (if j = 229 then 0x803da3fea8bb8cfac5eaba3ff6b191378fd else 0))))) else (if j < 259 then (if j < 241 then (if j < 238 then (if j = 233 then 0x803ff3b3a6b1a034f568c87f34222b0f97a else 0) else (if j = 238 then 0x8000191e3e3410ebaeb2e0ffb390d12822d else 0)) else (if j < 246 then (if j = 241 then 0x803ff83f00766536e10d9271fbd0694de05 else 0) else (if j < 257 then (if j = 246 then 0x803ff4fac2712b7715c1ab739a38405c9da else 0) else (if j = 257 then 0x803ff6daeb615ab5eab5b136ca0549514c1 else 0)))) else (if j < 279 then (if j < 260 then (if j = 259 then 0x800015b1f689e869a5889438d93d9e0d203 else 0) else (if j = 260 then 0x800207e22a3e1a7bc250c87ff5b11d15602 else 0)) else (if j < 281 then (if j = 279 then 0x8000161a678be1e63a38797019c5bf2de34 else 0) else (if j < 284 then (if j = 281 then 0x800014b23378e63b458a547aabfda42c9b1 else 0) else (if j = 284 then 0x803b48acd2841057c3ff68efc8293a1a3b6 else 0)))))) else (if j < 351 then (if j < 329 then (if j < 302 then (if j < 298 then (if j = 294 then 0x80001766554edaeace37b8faf66d282d1f6 else 0) else (if j = 298 then 0x8039067f77b0d7a415a88dbff5fa291c9b2 else 0)) else (if j < 306 then (if j = 302 then 0x803f9412d0b7888bc1d7c3fff665be2acf0 else 0) else (if j < 326 then (if j = 306 then 0x800191aa4c9bad8bf5082abffdf9e12cd45 else 0) else (if j = 326 then 0x80363bdf295d18055997553ff9e18111e6c else 0)))) else (if j < 343 then (if j < 342 then (if j = 329 then 0x800013be3f83a7abb95d3ff8ac39df3c998 else 0) else (if j = 342 then 0x803ff3db79d4da24dd65b6bc62de53299b0 else 0)) else (if j < 346 then (if j = 343 then 0x803ffc5d5c569b0b49b059fd59bde40d23e else 0) else (if j < 350 then (if j = 346 then 0x803ffbed2c7359db1da84ff688ce233b615 else 0) else (if j = 350 then 0x803899b77b58197509df61bff9e5510de79 else 0))))) else (if j < 382 then (if j < 362 then (if j < 356 then (if j = 351 then 0x800018425949182ab245b8726565364f62d else 0) else (if j = 356 then 0x803ff47167b29f3bbdd19fbd558de212221 else 0)) else (if j < 368 then (if j = 362 then 0x803ff9cd7448248c05b064710971d73a243 else 0) else (if j < 377 then (if j = 368 then 0x80299730ee4be3bb92f87b39a879510070a else 0) else (if j = 377 then 0x803ff5021cf06035d56b799fbffd1351dc7 else 0)))) else (if j < 385 then (if j < 383 then (if j = 382 then 0x801aa5215b71abfae620953f4872300056c else 0) else (if j = 383 then 0x80001556337a20ab01c65cac2a1df15f5d6 else 0)) else (if j < 395 then (if j = 385 then 0x8000163a2a9355daf5e196ef89d96760150 else 0) else (if j < 396 then (if j = 395 then 0x800013757a8aad49c23c566d49663b4b613 else 0) else (if j = 396 then 0x803c9df1e16119d611fdffdeb635ab5518a else 0))))))))

private theorem window0 : allNat 16 (fun d => checkPair 403 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 403 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 403 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 403 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 403 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 403 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 403 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 403 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 403 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 403 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 403 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 403 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 403 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 403 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 403 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 403 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 403 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 403 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 403 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 403 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 403 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 403 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 403 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 403 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 403 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 403 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 403. -/
theorem checked : Rows 403 404 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row403

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
