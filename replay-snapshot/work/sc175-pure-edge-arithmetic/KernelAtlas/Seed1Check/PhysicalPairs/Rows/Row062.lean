import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row062

private def oHint (j : Nat) : Nat := (if j < 160 then (if j < 153 then (if j < 142 then (if j < 129 then (if j = 128 then 0x60f424066cf1eb234d4c006c98fecd6d67d else 0) else (if j < 130 then (if j = 129 then 0x6374b45a61f2ad42c53f006a599ee06867a else 0) else (if j = 130 then 0x57b2c40a7bedeaf20da0006cc82aa77ba9d else 0))) else (if j < 151 then (if j < 143 then (if j = 142 then 0x71486ea60a264a96c38571fff33888afa30 else 0) else (if j = 143 then 0x6a078f71eb174aa73f9373fff31062c69fd else 0)) else (if j < 152 then (if j = 151 then 0x77082e9dd926086787ab787ff36c7eb4201 else 0) else (if j = 152 then 0x57b1355273eaaa714d9c006c881a877bac5 else 0)))) else (if j < 156 then (if j < 154 then (if j = 153 then 0x5d7295365aeb2cc14598006af90ea578292 else 0) else (if j < 155 then (if j = 154 then 0x55ef66124fe5eab005f3026c67fe75842b6 else 0) else (if j = 155 then 0x546df6766cdbe9a005f50a2ac79e55852e4 else 0))) else (if j < 158 then (if j < 157 then (if j = 156 then 0x54e8478e3ec1e570068921ea36ba1a902d4 else 0) else (if j = 157 then 0x536ab6b249d167700655172b66f23f8dec5 else 0)) else (if j < 159 then (if j = 158 then 0x4eef05b27fe1e920060303ec772a58882f2 else 0) else (if j = 159 then 0x54b0657255e169611df3006d87ae87852a9 else 0))))) else (if j < 198 then (if j < 163 then (if j < 161 then (if j = 160 then 0x5cb2a4ca48ef6d3169a2006b58fac878e6a else 0) else (if j < 162 then (if j = 161 then 0x53eba69662d6a910061412aa47525687ed1 else 0) else (if j = 162 then 0x54ecb65657d5e9d00627116a978e5a8a2b6 else 0))) else (if j < 196 then (if j < 164 then (if j = 163 then 0x51e9871664c4665006671da9c6aa208f6ee else 0) else (if j = 164 then 0x5629178251c466d006571ee917122e8c6d8 else 0)) else (if j < 197 then (if j = 196 then 0x75497e2a183307b777606ebff380c1a6216 else 0) else (if j = 197 then 0x7107ee620e2a4d368b62717ff3308aaee34 else 0)))) else (if j < 201 then (if j < 199 then (if j = 198 then 0x7888fdde392d4c569b546e3ff3b8afa5a1e else 0) else (if j < 200 then (if j = 199 then 0x6f078eca0a228ba74759717ff35483bfdee else 0) else (if j = 200 then 0x7306eeb9e61dcdc6b39778fff35455bda09 else 0))) else (if j < 205 then (if j < 204 then (if j = 201 then 0x72087ed6231b49d7477a70fff3948bbb5eb else 0) else (if j = 204 then 0x6d874f85c9158828539b787ff34c64cfdb6 else 0)) else (if j < 206 then (if j = 205 then 0x79c97e32122a4777778c727ff3c8acaa5fa else 0) else (if j = 206 then 0x7ec8ed7a01368b372f6c763ff3e4a8a79f2 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 411 then (if j < 381 then (if j < 305 then (if j < 293 then (if j < 251 then (if j < 241 then (if j = 78 then 0x803ff67e18b8a24984e484a1932ddc74f5b else 0) else (if j = 241 then 0x80385559288b1cb74bb76815a6020f5dbff else 0)) else (if j < 276 then (if j = 251 then 0x803ff09f1e8577f63d9562980b03e253902 else 0) else (if j = 276 then 0x800014ba1c9e5d5db8fa5c62e91e0db6934 else 0))) else (if j < 297 then (if j < 295 then (if j = 293 then 0x800017dd23a7e4e889d68cd9a951de452eb else 0) else (if j = 295 then 0x800017b942a5a848a58b8919d92de44b6e2 else 0)) else (if j < 298 then (if j = 297 then 0x8000175d73a82818bd6386195941e54fede else 0) else (if j < 300 then (if j = 298 then 0x800017113daca61955958958a95de0496f4 else 0) else (if j = 300 then 0x8000170d3ea99e1a19f289d9194de846af4 else 0))))) else (if j < 334 then (if j < 308 then (if j < 306 then (if j = 305 then 0x8000163d6fa1619a51cf8618e919f34c6f0 else 0) else (if j = 306 then 0x8000167d52ab950bee1886d9391df248ef8 else 0)) else (if j < 312 then (if j = 308 then 0x8000134a4999dbdf60e85c6368ea09bd123 else 0) else (if j < 333 then (if j = 312 then 0x8000159e1097a63b8ce45ee2291215b1146 else 0) else (if j = 333 then 0x800016b143a820fb05a08718b919e84a304 else 0)))) else (if j < 349 then (if j < 336 then (if j = 334 then 0x800016617e9aa3fab592839928e1f84faf3 else 0) else (if j = 336 then 0x800015ed69a8182cc5c983585905f34df05 else 0)) else (if j < 379 then (if j = 349 then 0x800d652e2a99993ffc9179ddb855f96c283 else 0) else (if j < 380 then (if j = 379 then 0x80001982748d58352e28836988fd5469a20 else 0) else (if j = 380 then 0x80001996a2769c854606882a88d55d62e19 else 0)))))) else (if j < 396 then (if j < 391 then (if j < 383 then (if j < 382 then (if j = 381 then 0x800019dec389da8405f3866a98e54769a15 else 0) else (if j = 382 then 0x800019a2ab8d98857dce7faa79115b6c209 else 0)) else (if j < 389 then (if j = 383 then 0x80001996e3791e54a1c7866bb8d95664a09 else 0) else (if j < 390 then (if j = 389 then 0x800018ba57879995ba5582a988fd5a66a2b else 0) else (if j = 390 then 0x800018de636b9f96622a88e9e8e16d5da22 else 0)))) else (if j < 393 then (if j < 392 then (if j = 391 then 0x800018d6ae8bdb44422982ab08f1446961e else 0) else (if j = 392 then 0x800017b66c881d454e6082aa29095066a27 else 0)) else (if j < 394 then (if j = 393 then 0x800018928272616522368aea58e1545fa25 else 0) else (if j < 395 then (if j = 394 then 0x8000193e4d7b5c864e1d8728f8f96964a1b else 0) else (if j = 395 then 0x800018b26399d894e2477fe939254a6f21e else 0))))) else (if j < 406 then (if j < 403 then (if j < 397 then (if j = 396 then 0x800018c2888859f5f20c7f2a79116168e14 else 0) else (if j = 397 then 0x800018d6946961a57a1c8ca9d8ad6b6260f else 0)) else (if j < 404 then (if j = 403 then 0x8000180a5672a6c6b1c071a788d19f839e0 else 0) else (if j < 405 then (if j = 404 then 0x800018ae7f74a576598f736788e5a57bdec else 0) else (if j = 405 then 0x800018667a7fe01601e975a938f1807a5f0 else 0)))) else (if j < 408 then (if j < 407 then (if j = 406 then 0x8000192a9e845fc529bb79a8c9097b73e00 else 0) else (if j = 407 then 0x80001846638324c5e1b775a759098a7f1ec else 0)) else (if j < 409 then (if j = 408 then 0x800018265485a095a61977e8c8ed6d7fdee else 0) else (if j < 410 then (if j = 409 then 0x80001922456ee2c705c575e7b8e5a2809d0 else 0) else (if j = 410 then 0x800019a27370e176b595786778edaa799db else 0))))))) else (if j < 437 then (if j < 426 then (if j < 415 then (if j < 413 then (if j < 412 then (if j = 411 then 0x8000196a65811cf5d5f67c28f90578789e5 else 0) else (if j = 412 then 0x800018ca457cdd36921d786948f17e7e5d7 else 0)) else (if j < 414 then (if j = 413 then 0x800018ba67929af51a2d7ca999295a781f2 else 0) else (if j = 414 then 0x8000185a287ea36735c27466d911a4849c7 else 0))) else (if j < 423 then (if j < 421 then (if j = 415 then 0x800018fa428163b6dd8477a55901b5825ce else 0) else (if j = 421 then 0x8000153d82a1c2cb7f9c4d9fc811f5d7974 else 0)) else (if j < 424 then (if j = 423 then 0x8034a7b7ff5ca16565347ab578716679557 else 0) else (if j < 425 then (if j = 424 then 0x803446efff5563157d627bb5f8815f7a14b else 0) else (if j = 425 then 0x803567c7ff57e096052679f738815a7455a else 0))))) else (if j < 431 then (if j < 428 then (if j < 427 then (if j = 426 then 0x80361797ff59205609327c37e87d5c77139 else 0) else (if j = 427 then 0x8035c7f3ff6120556d217cb7a8795877940 else 0)) else (if j < 429 then (if j = 428 then 0x803547a7ff5ba194c9607cb6c8755c7cd36 else 0) else (if j < 430 then (if j = 429 then 0x8035b72fff50e1466d457bb858915874d3e else 0) else (if j = 430 then 0x8035a7a3ff5920e5dd307c7878855075142 else 0)))) else (if j < 433 then (if j < 432 then (if j = 431 then 0x8035d713ff5b61e575557eb898854f79525 else 0) else (if j = 432 then 0x80379803ff585de6d50f7cfaa881537152b else 0)) else (if j < 434 then (if j = 433 then 0x803677b7ff48dff6156e7cb988815078d22 else 0) else (if j < 436 then (if j = 434 then 0x8037286fff519e45dd467c7a5875497652a else 0) else (if j = 436 then 0x803767c7ff619f74e95a7e79b87d4d7b112 else 0)))))) else (if j < 765 then (if j < 658 then (if j < 439 then (if j < 438 then (if j = 437 then 0x8038a79fff609d96412f7efb58815175d08 else 0) else (if j = 438 then 0x8039b837ff5fdc65e5357fbd48793f750fc else 0)) else (if j < 631 then (if j = 439 then 0x8037f7b7ff521ef5a1757f3b787d447a900 else 0) else (if j < 635 then (if j = 631 then 0x80001aa52f40278982569fd3c56a6b88a5d else 0) else (if j = 635 then 0x80001ae9306a6497a63c905a56a65774e48 else 0)))) else (if j < 712 then (if j < 711 then (if j = 658 then 0x803a6585dc5dd1dffe2a8e26a430a0bfab7 else 0) else (if j = 711 then 0x803ffda1515163a4f28e5db317f511949fc else 0)) else (if j < 763 then (if j = 712 then 0x803ffb511f71e3c5ba9f617357851793e01 else 0) else (if j < 764 then (if j = 763 then 0x803d8ffdd51ae4f48a5256f0a8793792a01 else 0) else (if j = 764 then 0x80369ffe1f036344fa645c2cc86977905f7 else 0))))) else (if j < 772 then (if j < 769 then (if j < 768 then (if j = 765 then 0x80336ffe2106e4e506365eea48918990df5 else 0) else (if j = 768 then 0x803ffd7d9145a3456a6d57b258292a91e07 else 0)) else (if j < 770 then (if j = 769 then 0x803fff959d26a0a4aeb457f3281926969ee else 0) else (if j < 771 then (if j = 770 then 0x803ffd3d82491eb592c0577367c536951f7 else 0) else (if j = 771 then 0x803ffc6d735ee0b5828f5cf1d7fd199bdec else 0)))) else (if j < 775 then (if j < 773 then (if j = 772 then 0x803fff71b52160e57a8054b148a9289d1d9 else 0) else (if j = 773 then 0x803ffd15bb3fde260e9f52b1e82946969f2 else 0)) else (if j < 776 then (if j = 775 then 0x803ffeada84722a3fa6b5ab138390d9c1fd else 0) else (if j < 777 then (if j = 776 then 0x803ffefdda2a5e64cea850b1c82540999fa else 0) else (if j = 777 then 0x803fffb5f12362b44a594c703871459960b else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 62 oHint uHint (62+k)) 720 1 := by
  decide +kernel


theorem checked : Rows 62 63 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row062

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
