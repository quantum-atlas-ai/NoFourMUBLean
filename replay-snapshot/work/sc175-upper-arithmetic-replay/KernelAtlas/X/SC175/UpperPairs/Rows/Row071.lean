import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row071
private def orth (j : Nat) : Nat := (if j < 229 then (if j < 147 then (if j < 97 then (if j < 77 then (if j = 75 then 0x66001e251c379fce9cdbe051e698b7f4532 else 0) else (if j < 84 then (if j = 77 then 0x9740159f623c78f4699d2d78a5372b6e58e else 0) else (if j = 84 then 0x1c3815a8e1ffd0cf08e83ae07f0d00e18c5 else 0))) else (if j < 124 then (if j < 117 then (if j = 97 then 0xc145c833783df911f577573ff45baa2d131 else 0) else (if j = 117 then 0x7dc01ef10536976ead45ebdb3634bae28cd else 0)) else (if j < 128 then (if j = 124 then 0x88001d755849d7de5512d25be634bad515e else 0) else (if j = 128 then 0x2034e54528ffcdae75105d616d5937e644f else 0)))) else (if j < 177 then (if j < 160 then (if j < 155 then (if j = 147 then 0xcec248506f089ae4de95f13ae0d35ffc93 else 0) else (if j = 155 then 0xa5001767a52d3803158840fd852f914b51d else 0)) else (if j < 169 then (if j = 160 then 0x870014fb7043120f4156507c35813ddece4 else 0) else (if j = 169 then 0xf03fc2c3e14b9903abc844bff335206576d else 0))) else (if j < 200 then (if j < 191 then (if j = 177 then 0x9d80162baa39fce2b16c2e7ce42b9164d4b else 0) else (if j = 191 then 0xacc027bfa3167af44d531b7ff5cb304b5c4 else 0)) else (if j < 204 then (if j = 200 then 0x9d001e5d454691fe9945e422e5a0abc890d else 0) else (if j = 204 then 0xe4763457b147d722d3f430bff3cd4065f75 else 0))))) else (if j < 266 then (if j < 247 then (if j < 235 then (if j < 231 then (if j = 229 then 0x18f064b4b2ffd2ce8d524e99ef54cae78ec else 0) else (if j = 231 then 0xf0f5f25bc16494e3f7cc49fff2a97c58753 else 0)) else (if j < 237 then (if j = 235 then 0xcabff583a218dbe3c3ed30f3d450db9e399 else 0) else (if j = 237 then 0x9ec015a78231571f650648fca5f89ae5965 else 0))) else (if j < 251 then (if j < 250 then (if j = 247 then 0x77401d41343ddd5e152ae993961518d213d else 0) else (if j = 250 then 0x764015cfbd33d55ed0f73c38867cdcfa126 else 0)) else (if j < 258 then (if j = 251 then 0x2df5855132ffd24e00d75da6ed5108d3c71 else 0) else (if j = 258 then 0x87c01db0df4d165eb56ef59914314bd78e5 else 0)))) else (if j < 337 then (if j < 301 then (if j < 279 then (if j = 266 then 0xa2c1c477684212cfd95154fff4e907d7112 else 0) else (if j = 279 then 0x9200157b8e4a3822c5b948f9448f846e0eb else 0)) else (if j < 302 then (if j = 301 then 0x212c669801d4f8f446664259ee5f126a508 else 0) else (if j = 302 then 0x76e2404aeff4e9ec5bb4f515fecceffce5 else 0))) else (if j < 366 then (if j < 339 then (if j = 337 then 0xb442472b9c4dfae0f978637cf393ff360e8 else 0) else (if j = 339 then 0x2f3c44ce2ffc8dfd18b4616dfb124f28a1 else 0)) else (if j < 388 then (if j = 366 then 0xd5bb8517ad3216438fff2877d3b94280fae else 0) else (if j = 388 then 0xa50405c73f3a563f8d20473ff590fec3d72 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 366 then (if j = 339 then 0x800019ba7e75db65662e82e2b7a2206ba14 else 0) else (if j = 366 then 0x80001a3db37ddf574a00865c4a2a0c7c19d else 0)) else (if j < 392 then (if j = 385 then 0x8002d383997cc01a5efc8fe186615099e5b else 0) else (if j < 404 then (if j = 392 then 0x80363b8ded8e620006d5ae0f4b3d999858b else 0) else (if j = 404 then 0x803ff69d39fbc4ea5e4b4ca4cf82003c5b2 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 71 orth unbiased (71 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 1 (fun d => checkPair 71 orth unbiased (71 + (336 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 71 pass both released edge tests. -/
theorem checked : Rows 71 72 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window304
  · exact window320
  · exact window336
end Row071

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
