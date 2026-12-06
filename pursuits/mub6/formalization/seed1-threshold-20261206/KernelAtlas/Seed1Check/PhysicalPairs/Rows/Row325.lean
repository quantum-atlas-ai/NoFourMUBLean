import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row325

private def oHint (j : Nat) : Nat := (if j < 374 then (if j < 356 then (if j < 353 then (if j < 352 then (if j = 351 then 0xc6a43bed4885cc6f1520ad17079cafffd52 else 0) else (if j = 352 then 0xc1e3ab255b898d5ffce5a4d747b0e0f8155 else 0)) else (if j < 354 then (if j = 353 then 0xc9668be14080d08fa0d8b0d6e778a4ffd57 else 0) else (if j < 355 then (if j = 354 then 0xc6657b8d4d84901fb0d3add6d7a0bdffd3f else 0) else (if j = 355 then 0xc7269b994e80553ffc7aaed6c774d0f894d else 0)))) else (if j < 359 then (if j < 357 then (if j = 356 then 0xca674bc9447fd25ffcaab895e778b5f914e else 0) else (if j < 358 then (if j = 357 then 0xc927fbdd527cd44ffc81b554c784e9f4945 else 0) else (if j = 358 then 0xc7a77bd1557d510f9ccdaf5527c0d1ffd36 else 0))) else (if j < 372 then (if j = 359 then 0xc6a8ebd52e7a161ef4d9b397f75cbbffd26 else 0) else (if j < 373 then (if j = 372 then 0xcdea2c052279d41ffcb8c2d5f7509ef9d42 else 0) else (if j = 373 then 0xce6b1c4d207696effc87c2d626f4d0f991f else 0))))) else (if j < 450 then (if j < 441 then (if j < 375 then (if j = 374 then 0xca2a2c013978135f94cfb7d537a4bdffd2c else 0) else (if j = 375 then 0xca69abd1417a532ffcb2c1d3f794d9ed549 else 0)) else (if j < 442 then (if j = 441 then 0xca292c09317a15cf90a6b9567748d0ffd14 else 0) else (if j < 449 then (if j = 442 then 0xcaaa8c854275166f588eb755871508ffcfc else 0) else (if j = 449 then 0xcb6d8c2d1371173ffcacd21556d105e3518 else 0)))) else (if j < 453 then (if j < 451 then (if j = 450 then 0xcd2abc413377141ffca2c2141760e8fb50a else 0) else (if j < 452 then (if j = 451 then 0xd12e3ce1066e57aff892cb95f6a4ebffcdc else 0) else (if j = 452 then 0xcd2b0bf91b78150ffcbacad5673cc1f0d2e else 0))) else (if j < 454 then (if j = 453 then 0xccad6c110d72965ffcc2ca95a738c1f0d2b else 0) else (if j < 455 then (if j = 454 then 0xcc6c8c493174142ffcadc7d2f76903eed17 else 0) else (if j = 455 then 0xceafaced0d6a15fffcb3d35456b924f44c4 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 447 then (if j < 410 then (if j < 404 then (if j < 403 then (if j = 401 then 0x803b7ffe14289dd8b94bee97863a8841da3 else 0) else (if j = 403 then 0x800018c24f4cf1e7ed2e946585322bb7d08 else 0)) else (if j < 406 then (if j = 404 then 0x8000198a7751705798f0986664e63fb28fd else 0) else (if j < 409 then (if j = 406 then 0x80001a02815fea875cf99926a5123ba651f else 0) else (if j = 409 then 0x8000198a4f50ed9815279865653a28afd1b else 0)))) else (if j < 443 then (if j < 440 then (if j = 410 then 0x80001a2e7d552c57c8e59c2614f23eac10a else 0) else (if j = 440 then 0x8038130957bdd27b5ef1526456eae4f4801 else 0)) else (if j < 444 then (if j = 443 then 0x8038b747ff5e9b844de576f99591e97217b else 0) else (if j < 445 then (if j = 444 then 0x8039b6efff675984cdd9753b054deb6a998 else 0) else (if j = 445 then 0x8038b783ff6098c445fc7439f581e874180 else 0))))) else (if j < 482 then (if j < 457 then (if j < 456 then (if j = 447 then 0x80396723ff5bd9b531de757a259de56c990 else 0) else (if j = 456 then 0x803886ffff62158581ff72f9f5a5f06f985 else 0)) else (if j < 459 then (if j = 457 then 0x8037f63fff6c584496147679157a0971970 else 0) else (if j < 477 then (if j = 459 then 0x800017f67a69a99492287be7055eb365e00 else 0) else (if j = 477 then 0x803b4ffd7353d758a5aced19161a875115d else 0)))) else (if j < 506 then (if j < 484 then (if j = 482 then 0x803a5ffd3659995851c5ea1a16369353d3c else 0) else (if j < 486 then (if j = 484 then 0x8039dffd824916b901bbe7194662a34e550 else 0) else (if j = 486 then 0x803a2ffd4463926895eee999864aac55924 else 0))) else (if j < 569 then (if j = 506 then 0x803716b3ff659a54021477f7b5ba0678d55 else 0) else (if j < 615 then (if j = 569 then 0x800017ba669a15da3d537468087959ce905 else 0) else (if j = 615 then 0x80001982ac68e83361f284eb14e9bc7268d else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 0 16 := by
  exact cached_segment 325 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 16 16 := by
  exact cached_segment 325 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 32 16 := by
  exact cached_segment 325 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 48 16 := by
  exact cached_segment 325 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 64 16 := by
  exact cached_segment 325 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 80 16 := by
  exact cached_segment 325 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 96 16 := by
  exact cached_segment 325 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 112 16 := by
  exact cached_segment 325 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 128 16 := by
  exact cached_segment 325 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 144 16 := by
  exact cached_segment 325 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 160 16 := by
  exact cached_segment 325 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 176 16 := by
  exact cached_segment 325 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 192 16 := by
  exact cached_segment 325 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 208 16 := by
  exact cached_segment 325 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 224 16 := by
  exact cached_segment 325 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 240 16 := by
  exact cached_segment 325 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 256 16 := by
  exact cached_segment 325 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 272 16 := by
  exact cached_segment 325 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 288 16 := by
  exact cached_segment 325 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 304 16 := by
  exact cached_segment 325 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 320 16 := by
  exact cached_segment 325 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 336 16 := by
  exact cached_segment 325 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 352 16 := by
  exact cached_segment 325 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 368 16 := by
  exact cached_segment 325 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 384 16 := by
  exact cached_segment 325 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 400 16 := by
  exact cached_segment 325 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 416 16 := by
  exact cached_segment 325 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 432 16 := by
  exact cached_segment 325 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 325 oHint uHint (325+k)) 448 10 := by
  exact cached_segment 325 oHint uHint 448 10 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 325 326 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row325

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
