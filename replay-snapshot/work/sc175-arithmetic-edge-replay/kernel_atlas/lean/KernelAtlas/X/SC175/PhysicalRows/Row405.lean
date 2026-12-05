import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row405

private def orth (j : Nat) : Nat := (if j < 406 then (if j = 387 then 0x55713909b24a276bcd7c488fba3636487ff else 0) else (if j = 406 then 0x455bfac15d54ce6b9ad430dbe5e72d36bff else 0))
private def unbiased (j : Nat) : Nat := (if j < 180 then (if j < 92 then (if j < 39 then (if j < 14 then (if j < 3 then (if j < 1 then (if j = 0 then 0x8039eafdcc91d8276dd151121962523cbff else 0) else (if j = 1 then 0x800018c20b7e26675d906857db0d7e42b97 else 0)) else (if j < 13 then (if j = 3 then 0x803e6af0dc9b2d13ee306390fa7df5343ff else 0) else (if j = 13 then 0x803ff52e6bd5b502211d419fe41e897cf7a else 0))) else (if j < 20 then (if j < 16 then (if j = 14 then 0x803ff6358e7eefa736238a916b6d6347766 else 0) else (if j = 16 then 0x803ffbd5f65996ba999f41591a2e9431b85 else 0)) else (if j < 28 then (if j = 20 then 0x80380a2598bc4bcb2569005b5c524b6b33f else 0) else (if j < 34 then (if j = 28 then 0x803c9a5d3e84aa43ba866b0efab1f1327ff else 0) else (if j = 34 then 0x800017e17e7ea9e78a105816295a2967721 else 0))))) else (if j < 52 then (if j < 47 then (if j < 43 then (if j = 39 then 0x803769f1c8ae490ba5890059ebfa5d77f27 else 0) else (if j = 43 then 0x803ffa7dfc51d86c2d8e3b5e3a02492d3b2 else 0)) else (if j < 48 then (if j = 47 then 0x80001b2a1a76213621a84e592c5e2129b58 else 0) else (if j < 49 then (if j = 48 then 0x800016525e565e7882ae591ca7a9a775f6a else 0) else (if j = 49 then 0x800089253f506ae92e3d7a48585dac73fff else 0)))) else (if j < 61 then (if j < 58 then (if j = 52 then 0x803c49e8c294aaa582685f506a6a2e2dbff else 0) else (if j = 58 then 0x803ff575c65eb0672e9297d12b957645321 else 0)) else (if j < 64 then (if j = 61 then 0x8039b252fe5ee60782b285df0b4403497ff else 0) else (if j < 91 then (if j = 64 then 0x80001b6a7490a343e5435a9edda64005aeb else 0) else (if j = 91 then 0x803fff38fc5595867ae9ac94f8acd88a2d5 else 0)))))) else (if j < 144 then (if j < 109 then (if j < 95 then (if j < 93 then (if j = 92 then 0x800019799e529e598e72499129d1c97e392 else 0) else (if j = 93 then 0x803a86754937f18c5e0a2a90bda6f7007ea else 0)) else (if j < 99 then (if j = 95 then 0x80001a79bc68dfd7aa1d4d53dafa055ab61 else 0) else (if j < 102 then (if j = 99 then 0x803ff5f33077ab059560934a6c2cfb7333b else 0) else (if j = 102 then 0x800079b92e5129392a437389f7edcb73bff else 0)))) else (if j < 128 then (if j < 119 then (if j = 109 then 0x803ffbb23644db6a51813f582a56533cba6 else 0) else (if j = 119 then 0x8000185df77e679755ab6ad5eb416c453a7 else 0)) else (if j < 136 then (if j = 128 then 0x803d6bf9f78018d5462d3ed579aa64387ff else 0) else (if j < 143 then (if j = 136 then 0x803ff69a74792eb85103820f3c49225ab66 else 0) else (if j = 143 then 0x8038d336cc5b64c72ae47a5cab403f4ffff else 0))))) else (if j < 162 then (if j < 147 then (if j < 146 then (if j = 144 then 0x803ff722fa70edb748ce8acc5d0cf162353 else 0) else (if j = 146 then 0x8039b23ab672e72622f87f1c1a3c2b62bff else 0)) else (if j < 154 then (if j = 147 then 0x803cdc2e117d9117f9df438d4936b8467ff else 0) else (if j < 157 then (if j = 154 then 0x80001a9593635df82e5144d1daa60365f8d else 0) else (if j = 157 then 0x803fb943ff99d90454a523b446c1ca5bb47 else 0)))) else (if j < 169 then (if j < 167 then (if j = 162 then 0x803ff59ab47d2e37413ea3112a75417ca93 else 0) else (if j = 167 then 0x8003891504496c49aa648305b7c9bb7b7ff else 0)) else (if j < 171 then (if j = 169 then 0x803ff599817e337845d9a213ea814e42f42 else 0) else (if j < 176 then (if j = 171 then 0x80394d6b088a5ae3e4cfc6001d3cb43cff1 else 0) else (if j = 176 then 0x80001b12527e6465315e5a1cccb22d1af08 else 0))))))) else (if j < 297 then (if j < 226 then (if j < 204 then (if j < 188 then (if j < 185 then (if j = 180 then 0x803b863bff8d1168a4ff52f938658231ac2 else 0) else (if j = 185 then 0x80375d42d098d9f464c5bc413cecca3dfff else 0)) else (if j < 190 then (if j = 188 then 0x800017ae2e92673629a0721d3b7d503d742 else 0) else (if j < 202 then (if j = 190 then 0x803ffbf5ea379c2b09b73998ea3a77337ba else 0) else (if j = 202 then 0x8001b8596569ecd84600800b9a3d60567ff else 0)))) else (if j < 208 then (if j < 207 then (if j = 204 then 0x803ff5c5ff5e2d77227990518bc59f3c726 else 0) else (if j = 207 then 0x803c7a492aab298431f46b8e5b29f22cfff else 0)) else (if j < 223 then (if j = 208 then 0x803ff6bab076eb093cc8714f7ce10e69b58 else 0) else (if j < 224 then (if j = 223 then 0x803aeffddd6e8ea50a3ec549f778fb9fef4 else 0) else (if j = 224 then 0x803fc843ff9e0cd728e230f91755d143af8 else 0))))) else (if j < 251 then (if j < 234 then (if j < 229 then (if j = 226 then 0x800329acbe35aacabaa683422611f5967ff else 0) else (if j = 229 then 0x803a9b4d98ae59f6fd7d5755f88a4736fff else 0)) else (if j < 235 then (if j = 234 then 0x803ff4e9cfd179b41d113c64c4e6f95473f else 0) else (if j < 246 then (if j = 235 then 0x803ff729247271369e8f800efb85645cf59 else 0) else (if j = 246 then 0x803902367978a5a69f17795a5a1c5b657ff else 0)))) else (if j < 255 then (if j < 252 then (if j = 251 then 0x803ffb61a1a89ab51df357dce7a64f4777e else 0) else (if j = 252 then 0x800018cdaa6a2897f9f47192397d9d5f79e else 0)) else (if j < 285 then (if j = 255 then 0x803e91f2eb5167e74f0394220a240167b68 else 0) else (if j < 289 then (if j = 285 then 0x80001629d290e6172a3758d9ea6e0c4c728 else 0) else (if j = 289 then 0x803ffb5d8a7154fc3d7c3edbe9cad125b6e else 0)))))) else (if j < 364 then (if j < 315 then (if j < 302 then (if j < 299 then (if j = 297 then 0x803e34522ef1a294b5a37c516ffd045629e else 0) else (if j = 299 then 0x803ffb699352da1c5d8f42df48fac836b22 else 0)) else (if j < 305 then (if j = 302 then 0x8038cb55e59c96c7d1745150f8de7d3ebff else 0) else (if j < 308 then (if j = 305 then 0x80001bb2928ee483ad1464a33cbe720a272 else 0) else (if j = 308 then 0x80001b1a3085db97d944741b09ad2264f60 else 0)))) else (if j < 323 then (if j < 319 then (if j = 315 then 0x80001addb1699f47562950d6da4a3260b09 else 0) else (if j = 319 then 0x80001a19b0541f78a25c4711ca61f068b9d else 0)) else (if j < 330 then (if j = 323 then 0x80001ad9f875a1267dca55d90b9a1c40b15 else 0) else (if j < 339 then (if j = 330 then 0x803e481571784d8807cf459468c617573ff else 0) else (if j = 339 then 0x803ffca1f9921375f1e555d976daf85d2f1 else 0))))) else (if j < 386 then (if j < 373 then (if j < 367 then (if j = 364 then 0x8037b7217b6f1487ffb9525538e5e1533ff else 0) else (if j = 367 then 0x803ffedad780572554abe784dd18902bf90 else 0)) else (if j < 382 then (if j = 373 then 0x803f0757db8b129830ef5abff685b3595de else 0) else (if j < 384 then (if j = 382 then 0x803ff5f59d4df9ba3587318f5993bd3cf32 else 0) else (if j = 384 then 0x803ff7bce388f1d6f2327f109ad95c6335d else 0)))) else (if j < 397 then (if j < 393 then (if j = 386 then 0x800014a0ff952cdab20c4bcfb97244a3ea7 else 0) else (if j = 393 then 0x80396efd1d4b7f945ce744916ed109473ff else 0)) else (if j < 402 then (if j = 397 then 0x8000191e24479b1982678ee065c9be70ecc else 0) else (if j < 407 then (if j = 402 then 0x800317bb3d7bd176164a6160da168400765 else 0) else (if j = 407 then 0x800016b68aad64f9e44c6adcacb2196a19e else 0))))))))

private theorem window0 : allNat 16 (fun d => checkPair 405 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 405 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 405 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 405 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 405 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 405 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 405 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 405 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 405 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 405 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 405 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 405 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 405 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 405 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 405 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 405 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 405 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 405 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 405 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 405 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 405 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 405 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 405 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 405 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 405 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 405 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 405. -/
theorem checked : Rows 405 406 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row405

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
