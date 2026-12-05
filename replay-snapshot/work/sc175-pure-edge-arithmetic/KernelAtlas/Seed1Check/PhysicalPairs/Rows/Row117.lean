import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row117

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x4eaa184dd1d9a93594ca3e1ae98fff4c1bc else 0) else (if j < 405 then (if j = 404 then 0x502b883de6e0294540b538dcb953ff4a5c9 else 0) else (if j = 405 then 0x4aaa3889c9dde705d8c63a1b09c3ff475ce else 0))) else (if j < 407 then (if j = 406 then 0x4bab68a5d1e3e88534b2321d19b3ff461d5 else 0) else (if j < 408 then (if j = 407 then 0x4bea18b5bcdce9a560c137dbb9ebff489be else 0) else (if j = 408 then 0x4928d8f1a5dae7b5b4da3b19ea2bff495bb else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x4e2a284dc6e3a6a58cdc3b1d1977ff459c3 else 0) else (if j < 411 then (if j = 410 then 0x4f6bd831dee9e6f538c1341f4937ff431d5 else 0) else (if j = 411 then 0x49a9a8b9ace7659594dc361d09dbff425cb else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x48a878b1a7e2a4261cec3d1b09ebff441c5 else 0) else (if j = 413 then 0x4428394586e4a4b5fce035da9a77ff42dc8 else 0)) else (if j < 415 then (if j = 414 then 0x4a68d889a9e0269608db3bdbd9dfff441bf else 0) else (if j = 415 then 0x4d6ad855c9e3e91564b9351ed98fff41dc7 else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x2e21aa58823335f4a39b9610a30fff0cf9e else 0) else (if j < 660 then (if j = 659 then 0x5390b75f906c0e553eae272bc771ec343ff else 0) else (if j = 660 then 0x598ff7f78f5d90054aa625ee8751dd2fbff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x5d4fd7b7696b4ec4c2da29ecd6edd73abff else 0) else (if j = 662 then 0x4d10e777ae70ccf46ac11caa67edfc37bff else 0)) else (if j < 664 then (if j = 663 then 0x5290b74f8f730c849edc25aa6781e43bbff else 0) else (if j = 664 then 0x52d0a7bb9b67cec4a2bd20ac67adeb343ff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x504f37b7b469cd44fe9c192c97b60c317ff else 0) else (if j < 667 then (if j = 666 then 0x4e8f77b3b469cc04c6c118acb7f5fd313ff else 0) else (if j = 667 then 0x51cf2803b7600e6492b916ee67edf82dfff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x590e97af95650ea55aa5212e6745f2303ff else 0) else (if j = 669 then 0x59cf778774738d241afe246b5725de407ff else 0)) else (if j < 671 then (if j = 670 then 0x4ccef7337b830ec1ff3d0fac082a0d367ff else 0) else (if j = 671 then 0x614e06e751699353cb2422f01665f435fff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 273 then (if j < 154 then (if j < 140 then (if j < 135 then (if j < 133 then (if j < 129 then (if j = 128 then 0x8000184e8f7c5989d55e81a557b9ec66a34 else 0) else (if j = 129 then 0x800017fa888fdb09114781e557cde769a24 else 0)) else (if j < 134 then (if j = 133 then 0x800017422e8b5718265a89e51b04f363e48 else 0) else (if j = 134 then 0x8000185a5a981646ee0e8b253ab11365a34 else 0))) else (if j < 137 then (if j < 136 then (if j = 135 then 0x80001702829110e8ba3d87a5db58eb62640 else 0) else (if j = 136 then 0x800015ba528114fa326287e5cb8ccb63a4b else 0)) else (if j < 138 then (if j = 137 then 0x8000166a1d9ad838ba2b88247b68e46863e else 0) else (if j < 139 then (if j = 138 then 0x800016fa7fa31487b5fe86252b40f669a33 else 0) else (if j = 139 then 0x80001442884aa52a3a5d4b68752e419ca4e else 0))))) else (if j < 146 then (if j < 144 then (if j < 141 then (if j = 140 then 0x8000150ead57e4999dfe4ca8859a2b97258 else 0) else (if j = 141 then 0x800013aa926167199a254e68254a3198261 else 0)) else (if j < 145 then (if j = 144 then 0x800015da6f4ea119527e4f6795962c9ca45 else 0) else (if j = 145 then 0x800016764947e2f842c150a755922f9de3b else 0))) else (if j < 148 then (if j < 147 then (if j = 146 then 0x800015627a62e2d8ca45526765ae1f98256 else 0) else (if j = 147 then 0x80001556375965192a7752671586329a249 else 0)) else (if j < 152 then (if j = 148 then 0x800014c67f5667988a5e4e28155a3499656 else 0) else (if j < 153 then (if j = 152 then 0x800018a66a891a18718a86e5d801de62e1f else 0) else (if j = 153 then 0x8000186e8497971745c086a7b85dc15ae2a else 0)))))) else (if j < 174 then (if j < 160 then (if j < 156 then (if j < 155 then (if j = 154 then 0x8000194e7a8d1536a6028b687881b253a2e else 0) else (if j = 155 then 0x800018d24d975a16c9cf8ae6e85dca5de0f else 0)) else (if j < 157 then (if j = 156 then 0x800019ee3988d4c4fe9c8fa998e1a44c61e else 0) else (if j = 157 then 0x80001966467f57662a618ba89889b553e25 else 0))) else (if j < 162 then (if j < 161 then (if j = 160 then 0x800018928d871717add585a81829c15a637 else 0) else (if j = 161 then 0x8000190e5388db16f9d78ba6f829cc5fa12 else 0)) else (if j < 172 then (if j = 162 then 0x800018ea598f1775ee3e8a290895b254622 else 0) else (if j < 173 then (if j = 172 then 0x80001b93181266e40a416ae7b52deb94e51 else 0) else (if j = 173 then 0x80028b83020061c6ce476ae59621d390e5c else 0))))) else (if j < 192 then (if j < 190 then (if j < 189 then (if j = 174 then 0x80028c171d0064a576306ae5f649cc8e25f else 0) else (if j = 189 then 0x8000174e5c8114a966298ae5ab28ee6323a else 0)) else (if j < 191 then (if j = 190 then 0x800017329196514911f088a59b6cef6562e else 0) else (if j = 191 then 0x800015ae239198ea061c8824cb9ccf6963b else 0))) else (if j < 194 then (if j < 193 then (if j = 192 then 0x80001752708e96d7f2168925fad8f966e39 else 0) else (if j = 193 then 0x8000157e729954b9762086a5eb60e86962a else 0)) else (if j < 229 then (if j = 194 then 0x800016e2808b15c969e489a61b14f268228 else 0) else (if j < 272 then (if j = 229 then 0x80001c42894a1c590d3a7a1cb5c5f6b8dff else 0) else (if j = 272 then 0x8000183d4ca4404d6eb9a5976ad88d7b6c9 else 0))))))) else (if j < 371 then (if j < 283 then (if j < 277 then (if j < 275 then (if j < 274 then (if j = 273 then 0x80078771ab9a801e2e879a194a10f17a2aa else 0) else (if j = 274 then 0x800019895d984e79ba8fa4d78a68b583a9b else 0)) else (if j < 276 then (if j = 275 then 0x8000186d7997891be288a057da5cbb806b2 else 0) else (if j = 276 then 0x8001c7f163a2401df29fa257fa94a67c6c0 else 0))) else (if j < 279 then (if j < 278 then (if j = 277 then 0x800019657096084b7281a6170a48b082aaf else 0) else (if j = 278 then 0x8000191d5f91d2f9b67aa0585a20c585e99 else 0)) else (if j < 280 then (if j = 279 then 0x80001979699a17189a3da0d89a38d188679 else 0) else (if j < 282 then (if j = 280 then 0x80001901739aceaace49a1580a5cc084696 else 0) else (if j = 282 then 0x800019ed5896d877a267a2d86a1cd089a76 else 0))))) else (if j < 308 then (if j < 285 then (if j < 284 then (if j = 283 then 0x800019b98c8ed638b23fa19819ece388e7c else 0) else (if j = 284 then 0x800019a1769b1e17a1f39e9959f0ea8da5a else 0)) else (if j < 291 then (if j = 285 then 0x80001a257c9ea14641e5a09959b10291a3c else 0) else (if j = 291 then 0x80001a31549558387a2fa457e9f4c88ca7d else 0))) else (if j < 312 then (if j < 309 then (if j = 308 then 0x80022701949cc01ebe8c9b984a48c67c2c9 else 0) else (if j = 309 then 0x800018959d8e4f3b3e479d183a00dc83ea1 else 0)) else (if j < 364 then (if j = 312 then 0x800019557e9997f969f39f98da00e08a272 else 0) else (if j < 365 then (if j = 364 then 0x8035fa75455e9896777d555b17815f6f3ff else 0) else (if j = 365 then 0x8035a9c579569ad63f7f565a279957727ff else 0)))))) else (if j < 612 then (if j < 537 then (if j < 397 then (if j < 377 then (if j = 371 then 0x8035893d20619ce6d78957da77a55c6dfff else 0) else (if j = 377 then 0x8035f9ed56531cf61f8e569a97c1536efff else 0)) else (if j < 510 then (if j = 397 then 0x803ff5bd38942bba2dc12fc9fda5f299ad5 else 0) else (if j = 510 then 0x803ffc14cea390ab25d1b21f95ce8d509fb else 0))) else (if j < 609 then (if j < 608 then (if j = 537 then 0x8000175ef68f9438918a5158a9d58c8aafc else 0) else (if j = 608 then 0x8000169a199ae428796f8b218b65ad60db4 else 0)) else (if j < 610 then (if j = 609 then 0x8000182ddc8fe51849718f209b39ad5d5cd else 0) else (if j < 611 then (if j = 610 then 0x8000170a64a31eb6f99c89606b6da263dce else 0) else (if j = 611 then 0x800017963b95dfe7d58f8ce0eb41a2611cc else 0))))) else (if j < 674 then (if j < 617 then (if j < 615 then (if j = 612 then 0x8000164a28a75f69714e8b627b919a60dad else 0) else (if j = 615 then 0x800018e27aa4dd45857c8b1f6b51a55e5f4 else 0)) else (if j < 658 then (if j = 617 then 0x800018a20c91a5c65d8d8f9fcab9dd5ddc7 else 0) else (if j = 658 then 0x8000176d7d4ca6abe6108b6095cef882d54 else 0))) else (if j < 703 then (if j < 676 then (if j = 674 then 0x800018f1619ca386c6145e52ea11e0a066d else 0) else (if j = 676 then 0x80001891498e22380e405ad389cdd2a4a7f else 0)) else (if j < 705 then (if j = 703 then 0x8037b4be7862d8ae05c17a12a6798affdcb else 0) else (if j < 745 then (if j = 705 then 0x8038a7f6353e99bd55e27f5286a96affdcd else 0) else (if j = 745 then 0x803798459862d9cd29e67c13167576ffdce else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 117 oHint uHint (117+k)) 656 10 := by
  decide +kernel


theorem checked : Rows 117 118 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row117

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
