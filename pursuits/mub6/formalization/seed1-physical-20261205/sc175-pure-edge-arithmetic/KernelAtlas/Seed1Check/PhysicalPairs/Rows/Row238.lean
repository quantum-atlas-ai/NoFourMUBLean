import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row238

private def oHint (j : Nat) : Nat := (if j < 432 then (if j < 429 then (if j = 425 then 0x37710d707b49200ffd12d6d32931c4ac8b2 else 0) else (if j < 430 then (if j = 429 then 0x3971edbc354ae0bffd34cb14aa19d7a6497 else 0) else (if j = 430 then 0x3c701d88015de00f894ecb58298dd19d4aa else 0))) else (if j < 434 then (if j = 432 then 0x4cb00c68016be36e5d76b11acabdeb8a8ce else 0) else (if j < 435 then (if j = 434 then 0x576d8b78017ca34d85a1a81dba9a007c8ef else 0) else (if j = 435 then 0x53ec7bf80179221d45b3a8dd8a49f0858f1 else 0))))

private def uHint (j : Nat) : Nat := (if j < 407 then (if j < 357 then (if j < 307 then (if j < 291 then (if j < 283 then (if j < 282 then (if j = 277 then 0x80393df9876cf11550e9ffdb57ecff63dc1 else 0) else (if j = 282 then 0x80392e5d6c75b0d3c92effde5790f95fdbd else 0)) else (if j < 284 then (if j = 283 then 0x803a7df99270724510d0ffdba804f4615ca else 0) else (if j < 285 then (if j = 284 then 0x803b2e8d987935c4886dffdc484cd55bde3 else 0) else (if j = 285 then 0x803cbe557e82f523f89cffde1814e1595d3 else 0)))) else (if j < 302 then (if j < 300 then (if j = 291 then 0x803b4e197675f2d4f4cbffdd17f4f25d9c9 else 0) else (if j = 300 then 0x8004d6be278c801bfb02906607914f5aac9 else 0)) else (if j < 305 then (if j = 302 then 0x800016fa667c40ab7b0b992627511561ed1 else 0) else (if j < 306 then (if j = 305 then 0x800016b62f83c32af72e9527476d2a5becb else 0) else (if j = 306 then 0x800d56b61e90801c32ef86a557718a616ad else 0))))) else (if j < 335 then (if j < 312 then (if j < 310 then (if j = 307 then 0x803215e9f2a0856ffdc0496309ca6b5ea59 else 0) else (if j = 310 then 0x803c2e05c96b74e6a41cffd7a87cdb675ef else 0)) else (if j < 326 then (if j = 312 then 0x803b7e6db573b585e01cffd94854da651e8 else 0) else (if j < 331 then (if j = 326 then 0x803e3e7d985f13336b3fffdcf901405954c else 0) else (if j = 331 then 0x803ede0d8d630ea4af50ffddf8854859d52 else 0)))) else (if j < 350 then (if j < 336 then (if j = 335 then 0x8005376a3d85001b27129326075d515eeb8 else 0) else (if j = 336 then 0x8006e7120e8f801b3f2a8da7179968556bc else 0)) else (if j < 354 then (if j = 350 then 0x8034e5c611950a2ffd8b48212a32556924c else 0) else (if j < 355 then (if j = 354 then 0x8037c54e128d498ffdd2486139525283e1a else 0) else (if j = 355 then 0x8037a4e6068acc2ffdd64ca1a8a2458fa0c else 0)))))) else (if j < 367 then (if j < 362 then (if j < 359 then (if j < 358 then (if j = 357 then 0x803b652e2280c93ffe004ce2787e3d95df5 else 0) else (if j = 358 then 0x803cb5261685457ffe374a2288de628e9e0 else 0)) else (if j < 360 then (if j = 359 then 0x803ff499d487077f22ad4426e8d6558e5c1 else 0) else (if j < 361 then (if j = 360 then 0x803ff7556e829b8c75da5e67b831a29d5ea else 0) else (if j = 361 then 0x803ff8751e84199c121460aa883dad96dc0 else 0)))) else (if j < 364 then (if j < 363 then (if j = 362 then 0x803ff751208b5dfc29f261aa881d94965df else 0) else (if j = 363 then 0x803ff6156d851facb1d05f67582189a05fd else 0)) else (if j < 365 then (if j = 364 then 0x803ff850e4895cfbc61e686d17fd9f8f5b4 else 0) else (if j < 366 then (if j = 365 then 0x803ff79524805e0c0a11666af81999955c5 else 0) else (if j = 366 then 0x803ff73d4d841c0c65f7596858699d9e5e6 else 0))))) else (if j < 373 then (if j < 369 then (if j < 368 then (if j = 367 then 0x803ff79d1785dc8bf2245c6bf89593929cf else 0) else (if j = 368 then 0x803ff7252580de6c4e116229b835959b1d0 else 0)) else (if j < 370 then (if j = 369 then 0x803ff81ce67fdd4be243646cc8499c939a9 else 0) else (if j < 371 then (if j = 370 then 0x803ff84c9e889f3ba64d6b6f07fd968e597 else 0) else (if j = 371 then 0x803ff72cd18e214bee1a69ad27f585909c5 else 0)))) else (if j < 376 then (if j < 374 then (if j = 373 then 0x803fa47a0d7c0acffe3c46e58876269c9db else 0) else (if j = 374 then 0x803ff532017d46ae2eca4ea6e8aa518e1a6 else 0)) else (if j < 403 then (if j = 376 then 0x803ff6813086e00c32065e6a783d879b9dd else 0) else (if j < 405 then (if j = 403 then 0x800018f9657d5baaddf89eda7a254f79a22 else 0) else (if j = 405 then 0x8000192d6282d6baea25a79959d5397ce2e else 0))))))) else (if j < 508 then (if j < 450 then (if j < 413 then (if j < 409 then (if j < 408 then (if j = 407 then 0x800018e95282da2afe0aa159ea41407a227 else 0) else (if j = 408 then 0x800019514787d63ada30a6196a09217e23a else 0)) else (if j < 411 then (if j = 409 then 0x8000195d4a7f579b361da819ba01327aa2b else 0) else (if j < 412 then (if j = 411 then 0x800019693a86536b3254af58a9d9177ca3b else 0) else (if j = 412 then 0x800019b53d89126b164aae58b9c50b80a41 else 0)))) else (if j < 441 then (if j < 414 then (if j = 413 then 0x80001959338e51daee6baed7d9e90781645 else 0) else (if j = 414 then 0x800019593886979b3214a558fa252a81a25 else 0)) else (if j < 442 then (if j = 441 then 0x803dd4e60981489ffe334523c8be3d981e7 else 0) else (if j < 445 then (if j = 442 then 0x803a94ce217f0d3ffdde5221686a1a9be00 else 0) else (if j = 445 then 0x800019715e8e6355de5c6d1799ae4c61e94 else 0))))) else (if j < 460 then (if j < 454 then (if j < 451 then (if j = 450 then 0x803ff53e3473476fee404863d8a22a9f1d5 else 0) else (if j = 451 then 0x803fa4461875cd1ffe304b65086a05a31da else 0)) else (if j < 455 then (if j = 454 then 0x803ff53e4b6a892eea7051a5485216a0dba else 0) else (if j < 459 then (if j = 455 then 0x803ff4de42678c5f8a4250e4d865eea71ce else 0) else (if j = 459 then 0x8036671e0beb53283146761adffd5b509e1 else 0)))) else (if j < 463 then (if j < 461 then (if j = 460 then 0x80367709e9e853c8c54a769b2ffd59509db else 0) else (if j = 461 then 0x8036b70dede41468c54c77db7ffd574f5d8 else 0)) else (if j < 503 then (if j = 463 then 0x803717560ae950981173759baffd59515d4 else 0) else (if j < 506 then (if j = 503 then 0x800018e1358b65f6a65a6b97e99a4f63a91 else 0) else (if j = 506 then 0x80001911548ce41636636f974992526328c else 0)))))) else (if j < 650 then (if j < 583 then (if j < 567 then (if j < 566 then (if j = 508 then 0x8036274de5e911d8b15e73dbeffd614f1d9 else 0) else (if j = 566 then 0x803ff8a6df44a977b96194168832883a6ce else 0)) else (if j < 576 then (if j = 567 then 0x803ff90b2c6066173ce090114a164441ede else 0) else (if j < 581 then (if j = 576 then 0x8000166dfb971f6cd4e2979c4a01e764de8 else 0) else (if j = 581 then 0x800016aa099add2d90aa969b7a09ee611ff else 0)))) else (if j < 647 then (if j < 646 then (if j = 583 then 0x800016a226931ccd44c7951bd9d5f45e212 else 0) else (if j = 646 then 0x8000168dd6a1240c18bc96db6a0a08681c9 else 0)) else (if j < 648 then (if j = 647 then 0x800015ea099a5ebd78c995da9a4dea62dfb else 0) else (if j < 649 then (if j = 648 then 0x800015de2a91de7d38e1941ada15f060e0e else 0) else (if j = 649 then 0x800015d21e9b588f50a2915a0a5dee5da26 else 0))))) else (if j < 719 then (if j < 655 then (if j < 654 then (if j = 650 then 0x80001661fd9ea1dcbca4959aaa2e0361df0 else 0) else (if j = 654 then 0x80001641fe9cde3e308e919afa36045f202 else 0)) else (if j < 656 then (if j = 655 then 0x800135d6349a14bffca28c1a1a31fa5a245 else 0) else (if j < 657 then (if j = 656 then 0x800015e633945bce44b38edb0a2e0156e32 else 0) else (if j = 657 then 0x8001661222a4563ffc638999ca520f57e41 else 0)))) else (if j < 750 then (if j < 742 then (if j = 719 then 0x803ff76f43711fa515ea38763b61d0136cc else 0) else (if j = 742 then 0x8000194d3152e6159b6791a328521851a19 else 0)) else (if j < 766 then (if j = 750 then 0x80009ffd533859385a285c9a1cb59d75252 else 0) else (if j < 778 then (if j = 766 then 0x803736b5295be1b67bff5e570a6da155b82 else 0) else (if j = 778 then 0x803826694456e1c6afff5f17da398e58789 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 238 oHint uHint (238+k)) 544 1 := by
  decide +kernel


theorem checked : Rows 238 239 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row238

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
