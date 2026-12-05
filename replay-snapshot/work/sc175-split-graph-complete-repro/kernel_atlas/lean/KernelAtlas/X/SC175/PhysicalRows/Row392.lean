import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row392

private def orth (j : Nat) : Nat := (if j < 391 then (if j = 255 then 0x7ca40141fb5c38c822b0ffc992e112693fa else 0) else (if j < 401 then (if j = 391 then 0xe84012fab338ef0752e8f05739190a4da46 else 0) else (if j = 401 then 0xd3ad300a309f918ceefc60904cdc7a72bff else 0)))
private def unbiased (j : Nat) : Nat := (if j < 197 then (if j < 88 then (if j < 33 then (if j < 21 then (if j < 6 then (if j < 5 then (if j = 3 then 0x803e06bd2a927db7f108a0d623fbff2da68 else 0) else (if j = 5 then 0x80001b06872189eaf6d7e6dfd054dd733a9 else 0)) else (if j < 13 then (if j = 6 then 0x803ffb9ec4541f9b2443939af6c4cd677e8 else 0) else (if j = 13 then 0x8000178a9f74dc28d5b4afd3865a2e63eb5 else 0))) else (if j < 26 then (if j < 22 then (if j = 21 then 0x800018a64558985a062acf1a73d98c4bb6d else 0) else (if j = 22 then 0x80001a65909915477a41bcd427bd69616ed else 0)) else (if j < 30 then (if j = 26 then 0x80001a0e485854c87a6ac712254ddf5e717 else 0) else (if j < 32 then (if j = 30 then 0x803ff47db0bfdd0bb974b5e24216582cf75 else 0) else (if j = 32 then 0x803e3a978a3f19d54de4742e77e983007cb else 0))))) else (if j < 60 then (if j < 52 then (if j < 45 then (if j = 33 then 0x803ff67ab481a6654defd65084dd336679c else 0) else (if j = 45 then 0x8035fbecb89f5fd9557fbc6018a9fe006e5 else 0)) else (if j < 53 then (if j = 52 then 0x803cf5652d8f7be8e546a69863c7ff27e51 else 0) else (if j = 53 then 0x8000191a794b93e9fa56d65a0311515cb7f else 0))) else (if j < 71 then (if j < 68 then (if j = 60 then 0x803ff5cd7ab0197b21f5b62072da2f32b73 else 0) else (if j = 68 then 0x8000162a89839f7995839897f74e4c5de88 else 0)) else (if j < 76 then (if j = 71 then 0x80363ae0f4b3d999858bb8ded8e620006d5 else 0) else (if j < 86 then (if j = 76 then 0x8000170231771e8979edbcd9358dea3d738 else 0) else (if j = 86 then 0x803ff87d915b21ccd194892506d5bf40716 else 0)))))) else (if j < 140 then (if j < 118 then (if j < 102 then (if j < 96 then (if j = 88 then 0x803863af74b9a4b614eade2970067e3928f else 0) else (if j = 96 then 0x803ff3f9879d600c19ffbc62b29e6b20f4f else 0)) else (if j < 115 then (if j = 102 then 0x803ff7f1485789ee0b3ee80a730b338cd91 else 0) else (if j = 115 then 0x8039227771ca21f61925d9eb80069435a76 else 0))) else (if j < 120 then (if j < 119 then (if j = 118 then 0x803ff886c621aaeb890290dc27a12b4bbba else 0) else (if j = 119 then 0x803e05795b5a999ffe45f10481ce4cbfe37 else 0)) else (if j < 125 then (if j = 120 then 0x803ff9b99d5e9b9d01827f281675e63a717 else 0) else (if j < 135 then (if j = 125 then 0x803ff5e95c9f1c8c49d4be249276152cf59 else 0) else (if j = 135 then 0x803ff68f1f8e4ea6fa5dcf0f95124f86a20 else 0))))) else (if j < 168 then (if j < 157 then (if j < 145 then (if j = 140 then 0x803fd36a46ffe6f409719f45fed10c61edd else 0) else (if j = 145 then 0x803ff8a2cb42aa4b887d8adca7311e4ffe3 else 0)) else (if j < 164 then (if j = 157 then 0x800019521266a4f5b246b1dbc4aa474b6df else 0) else (if j < 165 then (if j = 164 then 0x80001aae7132094ad2d3ea9e8041106d39a else 0) else (if j = 165 then 0x80001a7660314dcacab0e71d70ed135f3c2 else 0)))) else (if j < 175 then (if j < 174 then (if j = 168 then 0x80001945ef5ce6759e7eb1db04563a4c708 else 0) else (if j = 174 then 0x803ff909c0459eeca1d18323e6cdd63b73f else 0)) else (if j < 179 then (if j = 175 then 0x800018ca566397391232b9d535b5fa5c2f0 else 0) else (if j < 184 then (if j = 179 then 0x800018867a6618e8e605b6d3c5ce0d646d7 else 0) else (if j = 184 then 0x8038c54e70736b530af8bc0015e26175761 else 0))))))) else (if j < 307 then (if j < 251 then (if j < 225 then (if j < 211 then (if j < 202 then (if j = 197 then 0x803975466586e881b33ac40014968c76766 else 0) else (if j = 202 then 0x803a1505136a21effde7de886261c7d3a53 else 0)) else (if j < 212 then (if j = 211 then 0x803766826e69ae22c6b9afc016c2427b761 else 0) else (if j = 212 then 0x8039233b75c9a235192ed5abc0067b3ba84 else 0))) else (if j < 234 then (if j < 227 then (if j = 225 then 0x803ffaaefc39204bec77939997d8d4563f7 else 0) else (if j = 227 then 0x803fc385f3ffe44439dc8e89afcd2858aaf else 0)) else (if j < 243 then (if j = 234 then 0x800015eab08c21995d35915747a26768657 else 0) else (if j < 248 then (if j = 243 then 0x8000181e02651d3a3a01ce1a8429de3376a else 0) else (if j = 248 then 0x803ff62f096cd0f756d5d31075ca4f7f1f0 else 0))))) else (if j < 295 then (if j < 275 then (if j < 254 then (if j = 251 then 0x80001742848821e7818ec358b7c5f933ab0 else 0) else (if j = 254 then 0x803ff375c8bd5cdb39cbb5deb272842ab75 else 0)) else (if j < 284 then (if j = 275 then 0x800018fda38d57d8fa2facd3c8018d6bed4 else 0) else (if j < 288 then (if j = 284 then 0x803ffa5d657bd7bbe5a178e946521b43ecc else 0) else (if j = 288 then 0x80357b38a0a91de9b9a3b721b8b210006cc else 0)))) else (if j < 298 then (if j < 296 then (if j = 295 then 0x8000178e35725c8971fca45db63ddc63e9a else 0) else (if j = 296 then 0x803ff552d06f2da599e0b01686f8d79fac4 else 0)) else (if j < 303 then (if j = 298 then 0x803c98ebff791b03e13c7f39c4898a1875c else 0) else (if j < 304 then (if j = 303 then 0x8000196a5b48d21a5672d19d72ad5368b43 else 0) else (if j = 304 then 0x803ff952ed2ba49c70ad7f5a58a506607ae else 0)))))) else (if j < 357 then (if j < 333 then (if j < 312 then (if j < 311 then (if j = 307 then 0x803ff67b15751715b69bba12b5ca43991d2 else 0) else (if j = 311 then 0x803ffad1c951dc1c51667c24565a1e36f3d else 0)) else (if j < 328 then (if j = 312 then 0x803ff24b15a1478c6643d91b91c6b26462f else 0) else (if j = 328 then 0x803ff8dadb736325ed75ca4f36054a54bc8 else 0))) else (if j < 350 then (if j < 348 then (if j = 333 then 0x800017a1c38662ca757381d2f6e64c80ec2 else 0) else (if j = 348 then 0x80001a16865b5cb5da47ac2208e18842a65 else 0)) else (if j < 352 then (if j = 350 then 0x803bd18f58c2a8463529e4e86006774824f else 0) else (if j < 356 then (if j = 352 then 0x803ff6716dc15baaed7d992653261e52707 else 0) else (if j = 356 then 0x803dd4bd8194fdf938d0a218e34fff2fa5a else 0))))) else (if j < 378 then (if j < 361 then (if j < 360 then (if j = 357 then 0x800017ba3c67da3a0213a6a0654dca64ab1 else 0) else (if j = 360 then 0x803a4f759e59e02499f7ffd59461dc5fe35 else 0)) else (if j < 362 then (if j = 361 then 0x803ff3d1a2a15d8b862c9ea5140e703fac4 else 0) else (if j < 375 then (if j = 362 then 0x80392755706d1bb6c79a8098f72566507ff else 0) else (if j = 375 then 0x800d87bd403b25699f28c8633006b137f1c else 0)))) else (if j < 389 then (if j < 385 then (if j = 378 then 0x803e5e8a07575f342dfcffd2846a026821d else 0) else (if j = 385 then 0x803ff5d7208d57f41ab1924517021a99327 else 0)) else (if j < 393 then (if j = 389 then 0x80001816bc635a667a6ea490d2da69966ea else 0) else (if j < 396 then (if j = 393 then 0x800018f14547250a1a8d8ed5645a3599abe else 0) else (if j = 396 then 0x800017ce22c94ea785fa9f5e74f5297c346 else 0))))))))

private theorem window0 : allNat 16 (fun d => checkPair 392 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 392 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 392 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 392 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 392 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 392 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 392 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 392 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 392 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 392 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 392 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 392 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 392 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 392 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 392 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 392 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 392 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 392 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 392 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 392 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 392 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 392 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 392 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 392 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 392 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 392 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 392. -/
theorem checked : Rows 392 393 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row392

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
