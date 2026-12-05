import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row153

private def oHint (j : Nat) : Nat := (if j < 325 then (if j < 205 then (if j < 199 then (if j < 197 then (if j = 196 then 0x4addfae88d679e7bb664a0a22a8204ae801 else 0) else (if j < 198 then (if j = 197 then 0x4bde4a247d67617b967ca0233a45fcb0401 else 0) else (if j = 198 then 0x4c5c7ac4a067606afa6c9be27a920caf001 else 0))) else (if j < 201 then (if j < 200 then (if j = 199 then 0x4e5cba4c7569e34ae68098a29a8618af001 else 0) else (if j = 200 then 0x4d5d2a045b6522fbb2929f632a4206ae801 else 0)) else (if j < 204 then (if j = 201 then 0x4e1bbaf89660e13ae67c99a18ab622acc01 else 0) else (if j = 204 then 0x4e9c9aa05662a29b7e8e9b220a8e1aad801 else 0)))) else (if j < 320 then (if j < 316 then (if j < 206 then (if j = 205 then 0x4c5c4b148b635e9baa6e9fa1aaa212ac001 else 0) else (if j = 206 then 0x4c1cca886c6be0bbaa6aa1229a5604ae801 else 0)) else (if j < 319 then (if j = 316 then 0x8471291b462d268671c33fb2646212ffca3 else 0) else (if j = 319 then 0x8bb3076b782f231a15483a32742a17ffcc5 else 0))) else (if j < 322 then (if j < 321 then (if j = 320 then 0x8cf348576d2665c6fdd439b203e637ffcba else 0) else (if j = 321 then 0x8631b8f75726a4e612093db0e41230ffcb9 else 0)) else (if j < 323 then (if j = 322 then 0x8732183360345fe6be21417083c628ffccc else 0) else (if j = 323 then 0x8732085f5530228795d23b70740a28ffcd5 else 0))))) else (if j < 419 then (if j < 331 then (if j < 327 then (if j < 326 then (if j = 325 then 0x8eb477f77725638769f134f0838e4cffce7 else 0) else (if j = 326 then 0x8bf3083f7f2a62968e0b392f736e54ffce6 else 0)) else (if j < 328 then (if j = 327 then 0x85f227736a3b1b07de3443eeb3822affcf0 else 0) else (if j = 328 then 0x87b2c7876339db485e183eef739a24ffcf9 else 0))) else (if j < 417 then (if j < 416 then (if j = 331 then 0x87b2b7f7692e5fc7ae0739ee43a241ffcfd else 0) else (if j = 416 then 0x8cf4779f8e27e037721b3aee933e5fffcf1 else 0)) else (if j < 418 then (if j = 417 then 0x8d34c71f85341bd80e343d2f631a42ffd03 else 0) else (if j = 418 then 0x87f386df762e9cda5dc13d2f23d62fffcec else 0)))) else (if j < 779 then (if j < 767 then (if j < 766 then (if j = 419 then 0x82f267035e3c18393e2b44adc3b221ffcfb else 0) else (if j = 766 then 0xaeb020068480ed286a9654a42e66e2075d9 else 0)) else (if j < 778 then (if j = 767 then 0xacf0100680846d18be7754a5ce1adf0c5c1 else 0) else (if j = 778 then 0xa7b190067992ed881e645562de7f00109a2 else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0xacafc00689806c285aa756a65e1aba0a5dd else 0) else (if j = 780 then 0xa330c0066c99ad682a5557643e2eeb18590 else 0)) else (if j < 782 then (if j = 781 then 0xaaf2a0068e89ae382a684c648f22fb049b8 else 0) else (if j = 782 then 0xa8b150067f8ced484e6e4ea70ebadc0b9a5 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 415 then (if j < 301 then (if j < 293 then (if j < 272 then (if j < 231 then (if j = 229 then 0x8037295fff455b65fd6064bba6c948aa113 else 0) else (if j < 232 then (if j = 231 then 0x80360847ff459f16315c667ab70d49a6d16 else 0) else (if j = 232 then 0x80358873ff4e9f15b94d677a670546a691d else 0))) else (if j < 278 then (if j < 274 then (if j = 272 then 0x800015314ca90b1887e77cd469aa5540315 else 0) else (if j = 274 then 0x800016d1749757f61b6d7f1589924c446f2 else 0)) else (if j < 282 then (if j = 278 then 0x800016755a945c05ef767e14f98a5940303 else 0) else (if j = 282 then 0x800017297292dfb52b2d7ed5e98a50456e3 else 0)))) else (if j < 297 then (if j < 295 then (if j < 294 then (if j = 293 then 0x80001a2e4794a03489ba972848822165149 else 0) else (if j = 294 then 0x80001aca7b99a7124d699be9a8521660145 else 0)) else (if j < 296 then (if j = 295 then 0x80001a76639a2cb2d9159ce8a81a195e962 else 0) else (if j = 296 then 0x80001a7a8ba2b0c160e59d29f7f6155d95b else 0))) else (if j < 299 then (if j < 298 then (if j = 297 then 0x80001a4a99a5edb288be9b29a866165b955 else 0) else (if j = 298 then 0x800019da6d9f64e435459628a89a2060d52 else 0)) else (if j < 300 then (if j = 299 then 0x80001a1678981ca4e5a295e968b6236293a else 0) else (if j = 300 then 0x8000192e4d9dd187520b8fa878f63069131 else 0))))) else (if j < 333 then (if j < 304 then (if j < 302 then (if j = 301 then 0x800019fa6795e6037987962918421f64552 else 0) else (if j < 303 then (if j = 302 then 0x80001a065e9058f561fc93a908a22668135 else 0) else (if j = 303 then 0x80001a72678aa493c19b9929483a1d6354c else 0))) else (if j < 306 then (if j < 305 then (if j = 304 then 0x80001a5ea298291339079aea8852185d147 else 0) else (if j = 305 then 0x800019265f971c05f1c29068c8ae2b66947 else 0)) else (if j < 332 then (if j = 306 then 0x8000184647a781ca725a89e8593e406dd1e else 0) else (if j = 332 then 0x80001a42819364749d349a2938761f5e94c else 0)))) else (if j < 337 then (if j < 335 then (if j < 334 then (if j = 333 then 0x8000195657999b16a597926818d22c63d4b else 0) else (if j = 334 then 0x8000196e6d9023c5855b9468a86a2563158 else 0)) else (if j < 336 then (if j = 335 then 0x800019926a95525765e291a8c8ea3065d33 else 0) else (if j = 336 then 0x800018be5da0cea899e88da879263764d39 else 0))) else (if j < 400 then (if j < 378 then (if j = 337 then 0x800019ae9298a145852c9728d8722d5dd56 else 0) else (if j = 378 then 0x800018a15593e815f2377e9799b69971dc2 else 0)) else (if j < 401 then (if j = 400 then 0x800018eb2250acb57136911927ea5552294 else 0) else (if j = 401 then 0x800019c31c40a9d6bd1f959a67aa4251e93 else 0)))))) else (if j < 500 then (if j < 492 then (if j < 488 then (if j < 465 then (if j = 415 then 0x803ffbf94585a1c5523ec364c731e877516 else 0) else (if j < 487 then (if j = 465 then 0x80001851b95cdf675ef192d8e689d198e51 else 0) else (if j = 487 then 0x803ff85dd2f4e0174c7e9dda05066c522fd else 0))) else (if j < 490 then (if j < 489 then (if j = 488 then 0x803ff8c628dae31694749c97f57e8547b14 else 0) else (if j = 489 then 0x803ff959bedae06838799c1a155e594d710 else 0)) else (if j < 491 then (if j = 490 then 0x803ff849abe564e8505aa358555a6f4a30a else 0) else (if j = 491 then 0x803ff7fa03d066677c83969915625b54b16 else 0)))) else (if j < 496 then (if j < 494 then (if j < 493 then (if j = 492 then 0x803ff8ea17bee326a8e496d915b26f4d709 else 0) else (if j = 493 then 0x803ff8edd4c46477ccb2a1d7d5ca7943b09 else 0)) else (if j < 495 then (if j = 494 then 0x803ff7b9b3d524075101995a453e5a59aec else 0) else (if j = 495 then 0x803ff6e1e4dea716d4d09d18753e7654af4 else 0))) else (if j < 498 then (if j < 497 then (if j = 496 then 0x803ff7c9b8e522b6bcf4a2d8d54a854dee1 else 0) else (if j = 497 then 0x803ff7c62ebd68664cdc9b96c5ca8a49b08 else 0)) else (if j < 499 then (if j = 498 then 0x803ff84971c6a70914bb9e99458a4b51705 else 0) else (if j = 499 then 0x803ff80548d9e418b4efa3d9a55e60506e5 else 0))))) else (if j < 640 then (if j < 636 then (if j < 509 then (if j < 501 then (if j = 500 then 0x803ff695c9c52a6755089858c562595caf5 else 0) else (if j = 501 then 0x803ff71dabc72a2820d2a29745a6734c6fb else 0)) else (if j < 551 then (if j = 509 then 0x800019098d5161e84ebb93d836a1ea95a48 else 0) else (if j = 551 then 0x8000177a00a72278913a4ae78aa21aad8e4 else 0))) else (if j < 638 then (if j < 637 then (if j = 636 then 0x8000185a988adda4c21e71e8f979307fe1f else 0) else (if j = 637 then 0x8000189e7d9b98b516226ba879b13885212 else 0)) else (if j < 639 then (if j = 638 then 0x800018deb87b206529d77669d951357b617 else 0) else (if j = 639 then 0x8000183a987761e58dfa76e8d94d407b21c else 0)))) else (if j < 645 then (if j < 643 then (if j < 642 then (if j = 640 then 0x800018ce7a8adac619f87028997d4c7fe0e else 0) else (if j = 642 then 0x8000185e6d925a05264b6ea809853e81222 else 0)) else (if j < 644 then (if j = 643 then 0x8000181e419f9705e25567e769c5508760b else 0) else (if j = 644 then 0x800018b25ba39485226068e789ad438561f else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0x8000191ea6835cb4c60d75690945337c228 else 0) else (if j = 707 then 0x800017ba839d19f49e566aa8b9ad3384e1a else 0)) else (if j < 709 then (if j = 708 then 0x8000180657b011156e8160e779e1508a612 else 0) else (if j = 709 then 0x8000171248a1d815868b66a799c14d8820e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 153 oHint uHint (153+k)) 624 6 := by
  decide +kernel


theorem checked : Rows 153 154 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row153

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
