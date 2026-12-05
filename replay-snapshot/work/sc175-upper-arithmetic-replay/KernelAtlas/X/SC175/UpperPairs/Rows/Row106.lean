import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row106
private def orth (j : Nat) : Nat := (if j < 215 then (if j < 156 then (if j < 132 then (if j < 116 then (if j = 113 then 0x87bffd4933e7d7541d61d4146d90a769db8 else 0) else (if j < 120 then (if j = 116 then 0x7ebffcad39e9e1a3f4def3905f61565849f else 0) else (if j = 120 then 0x97c018797624f8136b7e33d644f389443f9 else 0))) else (if j < 135 then (if j < 134 then (if j = 132 then 0xfdaee53fff17d7c497b11b3c27650e417e7 else 0) else (if j = 134 then 0xeab485ab701dda863f782c3bc500e45cbff else 0)) else (if j < 152 then (if j = 135 then 0xda36452137ffcef3e39b478d6fa112553bf else 0) else (if j = 152 then 0x7dffc4d569f88e7fd8a3390ddf64f7ffd70 else 0)))) else (if j < 181 then (if j < 174 then (if j < 161 then (if j = 156 then 0x7a3ffdc569f5173414d9fb0e7de9164ad72 else 0) else (if j = 161 then 0x85bffd552ae4df239516dd907fa0cf6fd0d else 0)) else (if j < 176 then (if j = 174 then 0x8a001775c61076b533654ed105638c383f2 else 0) else (if j = 176 then 0x4549a68a3f3cfb3de00143cea76f48ddd6c else 0))) else (if j < 196 then (if j < 194 then (if j = 181 then 0x7b7d6509aae50e2edce7504cbffd0fe9142 else 0) else (if j = 194 then 0x7c7ff598e9e9127f5512498a4df516e91fe else 0)) else (if j < 209 then (if j = 196 then 0xfeb0f6f3c00f9b63cf9c1cbff75ca35c7a3 else 0) else (if j = 209 then 0x843ffc9d0cf59c54192cf2d58d79194bd36 else 0))))) else (if j < 307 then (if j < 269 then (if j < 248 then (if j < 221 then (if j = 215 then 0xe575264903ffd392ef7736141eccdc637cb else 0) else (if j = 221 then 0x80be44d8fdebd0effd115804def8f5df624 else 0)) else (if j < 256 then (if j = 248 then 0xd0f595513effced4bb544b911d6d4a4abf2 else 0) else (if j = 256 then 0x77be841180f0cd0ffcea5a84efd102e95ac else 0))) else (if j < 282 then (if j < 278 then (if j = 269 then 0xfff0f633eb2e9d820f7319f5fa6d1943779 else 0) else (if j = 278 then 0xd374e5a939ff1353f3304b969cd4f250fff else 0)) else (if j < 284 then (if j = 282 then 0x8d3ffd4d4bf10fd4f962da944ca0b14fe3b else 0) else (if j = 284 then 0x84027a05b136ef538f1b4bd98357284f7ff else 0)))) else (if j < 341 then (if j < 319 then (if j < 311 then (if j = 307 then 0xd57355cd3ffdd3f33f494011fd11315b3ff else 0) else (if j = 311 then 0x93c01721a13135a453653e53f663764c38a else 0)) else (if j < 335 then (if j = 319 then 0x4147e9e1e200739f10a93ecda6a37bd2dbc else 0) else (if j = 335 then 0x82bffe1921f41d4328ebf1cf7f30c05c944 else 0))) else (if j < 386 then (if j < 349 then (if j = 341 then 0x82fff51506f3922fd0d142ca9e44eef1e07 else 0) else (if j = 349 then 0x7b7ff5216ff0cc0f34f84b483f193ce81ae else 0)) else (if j < 387 then (if j = 386 then 0x897cd4c584eb123f40ad4e4e5ffcd6e5578 else 0) else (if j = 387 then 0x90fffd04d7ef1e83fd45dbd73e8ca461d50 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 355 then (if j = 349 then 0x800018d688645dc60a5479a4d801eb82dd8 else 0) else (if j < 377 then (if j = 355 then 0x80001802932c20bb21ea522417e600a25f5 else 0) else (if j = 377 then 0x800015a6c071a1c8f1ba602187c63d97ddb else 0))) else (if j < 402 then (if j < 400 then (if j = 391 then 0x8000191a40452c458a408865587993779fb else 0) else (if j = 400 then 0x800013da2c9224cab59d81622839eb7fde2 else 0)) else (if j < 406 then (if j = 402 then 0x8000120e37ae49ccbec26014397a4199a38 else 0) else (if j = 406 then 0x803ffa0a10b1c05d554e5f3128213f69287 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 106 orth unbiased (106 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 14 (fun d => checkPair 106 orth unbiased (106 + (288 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 106 pass both released edge tests. -/
theorem checked : Rows 106 107 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
  · exact window176
  · exact window192
  · exact window208
  · exact window224
  · exact window240
  · exact window256
  · exact window272
  · exact window288
end Row106

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
