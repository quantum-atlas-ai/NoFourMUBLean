import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row128

private def oHint (j : Nat) : Nat := (if j < 323 then (if j < 206 then (if j < 198 then (if j < 151 then (if j < 143 then (if j = 142 then 0x50de2a3cad63a00b926a9e2418e9f7c4801 else 0) else (if j = 143 then 0x529dba309c63a21b267799a3d90e05c4001 else 0)) else (if j < 196 then (if j = 151 then 0x525d2a448c65a05bb6739da408f9fec2801 else 0) else (if j < 197 then (if j = 196 then 0x50de4a88b3671edb665f9c23f8fdf7c6001 else 0) else (if j = 197 then 0x50de89eca566a11b62739c24d8c5efc7c01 else 0)))) else (if j < 201 then (if j < 199 then (if j = 198 then 0x525cea68c266607abe6c97a448fdfec7801 else 0) else (if j < 200 then (if j = 199 then 0x535d3a1c9f6922bab27695a4590605c6c01 else 0) else (if j = 200 then 0x521d89d88965625b72839be4b8d5f7c5401 else 0))) else (if j < 204 then (if j = 201 then 0x541c3aa0bb62615a927595e3593213c4401 else 0) else (if j < 205 then (if j = 204 then 0x539cfa648664a23b1a7e97a3b9260ac3c01 else 0) else (if j = 205 then 0x521ccab0b3639efb4e699be3691e04c3801 else 0))))) else (if j < 317 then (if j < 314 then (if j < 310 then (if j = 206 then 0x505d9a5899689feb86689ee458ddedc6401 else 0) else (if j = 310 then 0x656e27971f571b0ef03c69f6c46d2dffca4 else 0)) else (if j < 315 then (if j = 314 then 0x8db0c7eb4b3b2aa950dc42f2630a21ffce0 else 0) else (if j < 316 then (if j = 315 then 0x85aea68f7844e46dfc1d4c3233b9f5ffcc6 else 0) else (if j = 316 then 0x8b3098ab2e35e9b7416f43f0e2ea34ffce7 else 0)))) else (if j < 320 then (if j < 318 then (if j = 317 then 0x8bf108033a40e507d58947f092a22affcfa else 0) else (if j < 319 then (if j = 318 then 0x8a70d70f4947614a59394ab0c2da14ffcf9 else 0) else (if j = 319 then 0x8eb2973f5536e71a011d4071c2d626ffcfc else 0))) else (if j < 321 then (if j = 320 then 0x92333807522e29c7658c3eb1126e55ffcf8 else 0) else (if j < 322 then (if j = 321 then 0x8d71b8a33f2ea886adb6416f928a57ffcfa else 0) else (if j = 322 then 0x8d7227fb493aa3c719d9462f423a4affd0e else 0)))))) else (if j < 418 then (if j < 328 then (if j < 325 then (if j < 324 then (if j = 323 then 0x8cb2281f3a36a6b7d5903f6f829a42ffd16 else 0) else (if j = 324 then 0x8bb2775343411fd865da496f625e32ffd12 else 0)) else (if j < 326 then (if j = 325 then 0x92b507d3592c27b745c43970121e62ffd23 else 0) else (if j < 327 then (if j = 326 then 0x91f3b8176530a696b1cc3cee91de77ffd27 else 0) else (if j = 327 then 0x8b32c763553f9ec7d60148eda1f649ffd31 else 0)))) else (if j < 331 then (if j < 329 then (if j = 328 then 0x8bb3676f483edf481df5436ec22639ffd3a else 0) else (if j < 330 then (if j = 329 then 0x84b0c6974b4a5aec59304af0332dfeffd05 else 0) else (if j = 330 then 0x8832b677444a985a79dd4baf627615ffd24 else 0))) else (if j < 416 then (if j = 331 then 0x8c7387d74d33a3d791db3dad922a5bffd3e else 0) else (if j < 417 then (if j = 416 then 0x9135678f742da3e74def3fedf1b67bffd2b else 0) else (if j = 417 then 0x90f5f7136e391f779a1c422ef18e59ffd41 else 0))))) else (if j < 767 then (if j < 421 then (if j < 419 then (if j = 418 then 0x8bb4d6c76232600a09b040eef27644ffd24 else 0) else (if j < 420 then (if j = 419 then 0x86f356fb493fdb98fe1049ad223e38ffd38 else 0) else (if j = 420 then 0xa1b985eb9143622a05552a6b80c2deffd84 else 0))) else (if j < 486 then (if j = 421 then 0x99b9f547a340990bf58f316b80eeafffd91 else 0) else (if j < 766 then (if j = 486 then 0x3f9a43fca1d857784b8528ad5a0960ffca4 else 0) else (if j = 766 then 0xab7230069c81f007c67542247efad224594 else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0xaa71d0069c83ef782e5941e69e82cd2ad7b else 0) else (if j < 779 then (if j = 778 then 0xa3f3a0069194f087624342e34f0eee2e95a else 0) else (if j = 779 then 0xaaf14006a37e6e37da9343e78e86a627997 else 0))) else (if j < 781 then (if j = 780 then 0xa0b240068798efa78a4045656e8ed436d46 else 0) else (if j < 782 then (if j = 781 then 0xa9742006ae85b057925b37266f8ade26d66 else 0) else (if j = 782 then 0xa7728006a0892ed7ce633a695eeac02f54f else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 465 then (if j < 304 then (if j < 297 then (if j < 293 then (if j < 231 then (if j = 229 then 0x8037c93fff4b1a15ad78647c54a161cc4ed else 0) else (if j < 232 then (if j = 231 then 0x8036982bff4a5dd5ed73663b75015ec80f0 else 0) else (if j = 232 then 0x80361853ff539de5656566fb34fd5dc7cf5 else 0))) else (if j < 295 then (if j < 294 then (if j = 293 then 0x80001a1e3991a1942dd896a8f6722484941 else 0) else (if j = 294 then 0x80001aae6d97a8a1e5869aea262a1d81140 else 0)) else (if j < 296 then (if j = 295 then 0x80001a4a50986ed2852b9be8e5ee227f95e else 0) else (if j = 296 then 0x80001a3e7ca1b31100fa9baa15aa2180159 else 0)))) else (if j < 300 then (if j < 298 then (if j = 297 then 0x80001a128ba4aff230ce9969f6361c7dd51 else 0) else (if j < 299 then (if j = 298 then 0x800019b25f9d66a3e15d9529267e2281d4c else 0) else (if j = 299 then 0x800019fe6c951de491c094ea26a6238392e else 0))) else (if j < 302 then (if j < 301 then (if j = 300 then 0x80001926419a5267022d8f2976f22c89922 else 0) else (if j = 301 then 0x800019d65a93e7e3119f95a9961e248454d else 0)) else (if j < 303 then (if j = 302 then 0x80001a02538d5a25021b9329e6962687d28 else 0) else (if j = 303 then 0x80001a5a5987e63369b59869c6222383543 else 0))))) else (if j < 336 then (if j < 332 then (if j < 305 then (if j = 304 then 0x80001a2e9795eb02e91b992af62a1e7f93e else 0) else (if j < 306 then (if j = 305 then 0x8000191655941db595d98fe986a2298693c else 0) else (if j = 306 then 0x8000184e3da3c24a267d8969b746378e908 else 0))) else (if j < 334 then (if j < 333 then (if j = 332 then 0x80001a227290a634594a98a9b672227ed43 else 0) else (if j = 333 then 0x800019424a965c9665ae91a8d6de2983140 else 0)) else (if j < 335 then (if j = 334 then 0x8000194a618d65e53d6a936926662782d4f else 0) else (if j = 335 then 0x8000198a5f91936721ff90a9c6fe2b85922 else 0)))) else (if j < 458 then (if j < 378 then (if j < 337 then (if j = 336 then 0x800018b2529d0f9862028ca977363085d28 else 0) else (if j = 337 then 0x800019828695e2955d4196a906ee2b7415c else 0)) else (if j < 415 then (if j = 378 then 0x8000191d5480a816ca33785b37a687ad546 else 0) else (if j = 415 then 0x803ffb71348b22b51a54bca704bdfea34de else 0))) else (if j < 463 then (if j < 462 then (if j = 458 then 0x800019f1a251e3e78e7b93991529ffad225 else 0) else (if j = 462 then 0x800018ddde51e006bef391d8a515dbb1a46 else 0)) else (if j < 464 then (if j = 463 then 0x80001831db64db670f0a919964f5c1b3e51 else 0) else (if j = 464 then 0x800018a1bd596157aab69019154de7ada3d else 0)))))) else (if j < 501 then (if j < 493 then (if j < 489 then (if j < 487 then (if j = 465 then 0x80001865bb5d1de74f0691589505ceb0a5d else 0) else (if j < 488 then (if j = 487 then 0x803ff82db2fe2146e889a0da630297782a3 else 0) else (if j = 488 then 0x803ff89a06e5e426207b9f188382ad6f2b6 else 0))) else (if j < 491 then (if j < 490 then (if j = 489 then 0x803ff9199de72177cc829f1a734a88752b2 else 0) else (if j = 490 then 0x803ff80d88f0a607ec62a558f33e9a736a9 else 0)) else (if j < 492 then (if j = 491 then 0x803ff7c5e2db275710909a19536688796be else 0) else (if j = 492 then 0x803ff8b1f4cb245624ec9a5963aa9b746ac else 0)))) else (if j < 497 then (if j < 495 then (if j < 494 then (if j = 493 then 0x803ff8adb0d0e5b75cb8a3d8739ea56f6a2 else 0) else (if j = 494 then 0x803ff78192dfa536e10b9d5a7326897f296 else 0)) else (if j < 496 then (if j = 495 then 0x803ff6bdc0e7a8266cdba058d33e9f7a69c else 0) else (if j = 496 then 0x803ff7a193eee43654faa599631eaf77682 else 0))) else (if j < 499 then (if j < 498 then (if j = 497 then 0x803ff79a0ac8a9a5d4e59e9743cab2716a9 else 0) else (if j = 498 then 0x803ff7f94dd2e838a4c5a199936e7c792a7 else 0)) else (if j < 500 then (if j = 499 then 0x803ff7c124e5657848f7a69a132e8f79e85 else 0) else (if j = 500 then 0x803ff665a9cfab56e5149c98e36286806a1 else 0))))) else (if j < 642 then (if j < 509 then (if j < 502 then (if j = 501 then 0x803ff6dd87d26b67b4dca517c3869e75e9a else 0) else (if j < 508 then (if j = 502 then 0x803ff77986c9e886a949a298d392a278e80 else 0) else (if j = 508 then 0x800018edbb5c5d37eeca92191511d7b2e3e else 0))) else (if j < 637 then (if j < 636 then (if j = 509 then 0x800019258c51e0a84ac892183525e5aee4a else 0) else (if j = 636 then 0x8000184e908b5d94ea1d6ca94851469a9f5 else 0)) else (if j < 638 then (if j = 637 then 0x80001896769b58b53a216728d8814d9fde8 else 0) else (if j = 638 then 0x800018d6b37c602549d370aa282549965f3 else 0)))) else (if j < 707 then (if j < 645 then (if j < 644 then (if j = 642 then 0x8000184a649319f54e4e6968785d539cdf5 else 0) else (if j = 644 then 0x8000189e54a3548542636428088556a09f2 else 0)) else (if j < 671 then (if j = 645 then 0x80001916a2849c74e20a6fa948494693e07 else 0) else (if j = 671 then 0x803ff6e660c3723350e089106c41a36de73 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x800017ae7a9c5a04ce5766690881499fdec else 0) else (if j = 708 then 0x800017fa4fae913596855da7d8d562a29e6 else 0)) else (if j < 765 then (if j = 709 then 0x800016f63ca11845ba9162a7f89164a41db else 0) else (if j = 765 then 0x803ed792ae3afae5e1664aa5c73389ca001 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 128 oHint uHint (128+k)) 640 15 := by
  decide +kernel


theorem checked : Rows 128 129 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row128

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
