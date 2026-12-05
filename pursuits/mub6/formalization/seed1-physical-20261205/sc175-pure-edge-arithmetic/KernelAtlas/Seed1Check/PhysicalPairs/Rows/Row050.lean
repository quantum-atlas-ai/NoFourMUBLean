import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row050

private def oHint (j : Nat) : Nat := (if j < 475 then (if j < 468 then (if j < 387 then (if j < 385 then (if j = 384 then 0x9a05187ba0005e53238a413b0738734f7b3 else 0) else (if j < 386 then (if j = 385 then 0x9e44f8d7b5005ca2e78640bcc6f8a141bb2 else 0) else (if j = 386 then 0xa106782f9f005b746f77487c67088d42ba6 else 0))) else (if j < 466 then (if j < 388 then (if j = 387 then 0xa64508bfa10458d4477445fff6a89c383a9 else 0) else (if j = 388 then 0x9ec2d79be7005af3eb7e3cfca7588639fe5 else 0)) else (if j < 467 then (if j = 466 then 0xaa0648d394005d82afa7497da66078457c1 else 0) else (if j = 467 then 0xa884a823dc005d529b95433c16b08b3a7f8 else 0)))) else (if j < 471 then (if j < 469 then (if j = 468 then 0xad02b863cb03db7293a73fbf86647238fff else 0) else (if j < 470 then (if j = 469 then 0xb004c8afca04d9b2eb94453ff634ae2dbe2 else 0) else (if j = 470 then 0xac87f837af005ba3db874ebc967ca5387c0 else 0))) else (if j < 473 then (if j < 472 then (if j = 471 then 0xb288589b860459447b83533ff6149c357a5 else 0) else (if j = 472 then 0xaa0317a7ff08d813ef6d3f3ea6dcc3243f6 else 0)) else (if j < 474 then (if j = 473 then 0xab045787c9005be3aba2453d86b45d3ebf6 else 0) else (if j = 474 then 0xb2c6783b9f0fd7e49f614d3ff63cb22cbc2 else 0))))) else (if j < 612 then (if j < 608 then (if j < 476 then (if j = 475 then 0xb746a7a3b6015a1443a04f7ff6187731fe7 else 0) else (if j < 507 then (if j = 476 then 0xb7c697f3c00adb02fb9f4bbe35f49431fff else 0) else (if j = 507 then 0xcad77abd81e8c6e372f0cc9bbd54b100703 else 0))) else (if j < 610 then (if j < 609 then (if j = 608 then 0x69ee35d0df8d3ff8297d76a3ccc29f2297e else 0) else (if j = 609 then 0x68edd614b98e7ff899717624dc829a22983 else 0)) else (if j < 611 then (if j = 610 then 0x652e9654ee947ff7c14a7821dd32b124962 else 0) else (if j = 611 then 0x68ae7610e98e3ff8415878e36cdaa421176 else 0)))) else (if j < 615 then (if j < 613 then (if j = 612 then 0x6a2e16010289fff7cd7177e39d068923d7f else 0) else (if j < 614 then (if j = 613 then 0x63ae66990b977ff7393075220d969726567 else 0) else (if j = 614 then 0x656ea67d0a977ff7992076a30d4e9822570 else 0))) else (if j < 617 then (if j < 616 then (if j = 615 then 0x622f5688f0a03ff7b90d74a29d5abb1f163 else 0) else (if j = 616 then 0x66ae9634e1957ff81d4572247cf29c20185 else 0)) else (if j < 618 then (if j = 617 then 0x61ae6690b896bff80d557422dcfeb626162 else 0) else (if j = 618 then 0x53b1f6d0fcb23ff6150e6a62afa2a915534 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 331 then (if j < 244 then (if j < 168 then (if j < 143 then (if j < 132 then (if j < 109 then (if j = 82 then 0x8000149ab9a7d3d7c2505b26c83d64842a5 else 0) else (if j < 131 then (if j = 109 then 0x80001a995fbe5336a233a316b603205721b else 0) else (if j = 131 then 0x80001b59b5475e88265fa35b953a646d65f else 0))) else (if j < 140 then (if j < 136 then (if j = 132 then 0x80001a45ca4d6018aa3da45b054e726d651 else 0) else (if j = 136 then 0x8000197d294667e8e2a6aa17145eae7ee27 else 0)) else (if j < 142 then (if j = 140 then 0x8000198aa77a95d9d537a0a6d5ee5478d68 else 0) else (if j = 142 then 0x8000197dd491dc35fe3c9de49786615999e else 0)))) else (if j < 151 then (if j < 144 then (if j = 143 then 0x80001929c48c1d364a559d6447427e579a0 else 0) else (if j < 146 then (if j = 144 then 0x800019ee6079d40951aaa1e5369e3d7dd52 else 0) else (if j = 146 then 0x800019b264869538d98da0a566be387c156 else 0))) else (if j < 166 then (if j < 165 then (if j = 151 then 0x800019e1ae8f59c6da43a2a3977e625d18b else 0) else (if j = 165 then 0x803f3ffd2951a0a49e5d5c643a8a409750d else 0)) else (if j < 167 then (if j = 166 then 0x803fffa1823963243a6c6322cb0241970ec else 0) else (if j = 167 then 0x803ffd018f5e2475b20660225a9e4f93d16 else 0))))) else (if j < 189 then (if j < 181 then (if j < 172 then (if j = 168 then 0x803ffc75ed4266c54e2d66e09b1a4b948fa else 0) else (if j < 180 then (if j = 172 then 0x80001d824f08ecd39a6ea499262a3370272 else 0) else (if j = 180 then 0x80001c79d336de87ce50a85b953a5d6da53 else 0))) else (if j < 185 then (if j < 184 then (if j = 181 then 0x80001b55e43162b87a30aada954a7e69646 else 0) else (if j = 184 then 0x80001b25a05461a87608a51b95426c6ee49 else 0)) else (if j < 186 then (if j = 185 then 0x80001ae9f738a7075a1fa719e5ae8c66247 else 0) else (if j = 186 then 0x8000196dd058a497ca329f1a35be776c655 else 0)))) else (if j < 197 then (if j < 191 then (if j = 189 then 0x80001a6120486728da7cac56c45aa181228 else 0) else (if j < 196 then (if j = 191 then 0x800019390a5c2bb8aa51a857a4729c85e19 else 0) else (if j = 196 then 0x8000199def93d8b702059fe487da4c5dd85 else 0))) else (if j < 242 then (if j < 205 then (if j = 197 then 0x80001859d29760b60a229ae517766f519b9 else 0) else (if j = 205 then 0x80001a29ed8c56a75213a3a417be4663174 else 0)) else (if j < 243 then (if j = 242 then 0x803a4ffd535ae103ba4260e429f6289b52a else 0) else (if j = 243 then 0x803ffebd6e6623b3d2185ca20a8e6994114 else 0)))))) else (if j < 286 then (if j < 252 then (if j < 247 then (if j < 245 then (if j = 244 then 0x803ffef1a45923e38a1960635a723c9f8f6 else 0) else (if j < 246 then (if j = 245 then 0x803a8ffd3f4aa213da7b64220a8a4890127 else 0) else (if j = 246 then 0x803ffeb1c9376613a66166e08b3e5d92cea else 0))) else (if j < 249 then (if j < 248 then (if j = 247 then 0x803ffec9b351e793620162219ace3e9d8fa else 0) else (if j = 248 then 0x803ffc25f063a7a4b5d162a05aaa539990f else 0)) else (if j < 250 then (if j = 249 then 0x803ffd3de15c65b39e19629f9ada7d91907 else 0) else (if j = 250 then 0x803ffea9654467a4de2b60e11b3a529090c else 0)))) else (if j < 259 then (if j < 254 then (if j = 252 then 0x803ecffd03582614c6075aa3ca9a249c11f else 0) else (if j < 255 then (if j = 254 then 0x80391ffd2648e325024364240a3a0b9a12f else 0) else (if j = 255 then 0x803a4ffcfc4b26a4de3361e26a9e2394939 else 0))) else (if j < 262 then (if j < 261 then (if j = 259 then 0x8039effd874e23b3163e5fa27a660aa2130 else 0) else (if j = 261 then 0x803bdffd4c40a6139e656520daee548d51d else 0)) else (if j < 264 then (if j = 262 then 0x803ffeb1c33aaab3ba0b5e5fab8a1ca150a else 0) else (if j = 264 then 0x803fffe9ff2ea69232535661eb79f9aa10b else 0))))) else (if j < 323 then (if j < 317 then (if j < 289 then (if j = 286 then 0x800018328c6aa22516579aa8741ea040a6a else 0) else (if j < 316 then (if j = 289 then 0x8000187e7d66de96265698a8447e7a45e6c else 0) else (if j = 316 then 0x8000197aa192ddd8a0af9ee6f8c97c47a43 else 0))) else (if j < 321 then (if j < 320 then (if j = 317 then 0x800018caa8981b89d4999ce748d18744248 else 0) else (if j = 320 then 0x800018fea38d1b88112e9de6f8b98e45e42 else 0)) else (if j < 322 then (if j = 321 then 0x80001a2e5d931dd59986a1e518f19347e34 else 0) else (if j = 322 then 0x800019a25f98db566187a02578fd9b44a38 else 0)))) else (if j < 326 then (if j < 324 then (if j = 323 then 0x800019e68799d937e90aa26668ed8841e41 else 0) else (if j < 325 then (if j = 324 then 0x800018528d9718e9591f9c66c8cd9b43644 else 0) else (if j = 325 then 0x800019d68b94d61699a6a2a648e1974163b else 0))) else (if j < 328 then (if j < 327 then (if j = 326 then 0x80001ab24e9b98f3fa09a5a409419c4422c else 0) else (if j = 327 then 0x800019c2409f56d609e4a224a931a642234 else 0)) else (if j < 330 then (if j = 328 then 0x800019b67d9fd357c571a2e62911983de3e else 0) else (if j = 330 then 0x8000177ebd9b523c2cc999a798d9924224f else 0))))))) else (if j < 586 then (if j < 562 then (if j < 511 then (if j < 418 then (if j < 416 then (if j = 331 then 0x80001a9a4e9e95154deea76499399b3fa32 else 0) else (if j < 417 then (if j = 416 then 0x800019ea54981624f634a264091dab45630 else 0) else (if j = 417 then 0x8000197a779d11d66e00a1a58911a840237 else 0))) else (if j < 440 then (if j < 419 then (if j = 418 then 0x800018be8f929308b19c992688e18249654 else 0) else (if j = 419 then 0x80001916529cd3e7c9c59ea53909a144240 else 0)) else (if j < 510 then (if j = 440 then 0x803ff698cbb6a38a4de46f23e7ef4e27a21 else 0) else (if j = 510 then 0x8000197d6272588d31a2c6ea646a405618c else 0)))) else (if j < 514 then (if j < 512 then (if j = 511 then 0x800017e283599578b6989ca594875b37de9 else 0) else (if j < 513 then (if j = 512 then 0x800017fa8e54dce7d65c9c6634af44351f3 else 0) else (if j = 513 then 0x800017ce7f564fa96add9da5045f75379e1 else 0))) else (if j < 516 then (if j < 515 then (if j = 514 then 0x800017e2815a0f78daec9de5045f6c3addc else 0) else (if j = 515 then 0x800018a28f4c18673ec2a225e4875e349d8 else 0)) else (if j < 519 then (if j = 516 then 0x8000185286479ac7a6b2a0a5d4836630de6 else 0) else (if j = 519 then 0x800018a6914dd5f75ad7a225748b5f379d2 else 0))))) else (if j < 570 then (if j < 565 then (if j < 563 then (if j = 562 then 0x8036cffdba71138669afe51ee65e6446165 else 0) else (if j < 564 then (if j = 563 then 0x80376ffd717895971d8dec9e762e6c4455d else 0) else (if j = 564 then 0x8036cffd996bd6f66dadeade96626741d63 else 0))) else (if j < 568 then (if j < 567 then (if j = 565 then 0x80378ffd9b7e16f65968ec1df63e6a43967 else 0) else (if j = 567 then 0x80366ffdc97c12264593e11e76567245971 else 0)) else (if j < 569 then (if j = 568 then 0x8037bffda48896063d4aed5d36367b41568 else 0) else (if j = 569 then 0x8036dffd9c7f92a6cd88e7de163e7844564 else 0)))) else (if j < 573 then (if j < 571 then (if j = 570 then 0x80380ffd9b795875f97af09e663e504695c else 0) else (if j < 572 then (if j = 571 then 0x80381ffd8c8895969554ef5db622694655d else 0) else (if j = 572 then 0x80376ffda67653f669a7eb9ec64a5e47156 else 0))) else (if j < 584 then (if j < 574 then (if j = 573 then 0x8037fffdbe851545e95fea1e46365c48964 else 0) else (if j = 574 then 0x80370ffdc77a55e5a588e6de06765747d6d else 0)) else (if j < 585 then (if j = 584 then 0x8001b54a667e01effe2c906374e7494a5f2 else 0) else (if j = 585 then 0x800015966570c36e2eab9563a4677d409ef else 0)))))) else (if j < 663 then (if j < 596 then (if j < 589 then (if j < 587 then (if j = 586 then 0x800017427060d0daca78996474ab623a9ee else 0) else (if j < 588 then (if j = 587 then 0x80001596777b06df41f391e3c4fb46455f7 else 0) else (if j = 588 then 0x800017867e58d9896e4999a514cf4c375f9 else 0))) else (if j < 594 then (if j < 590 then (if j = 589 then 0x800016464e73c5bce2b695a3a47b6c445ea else 0) else (if j = 590 then 0x800017664469120a328d98a3d4cb53405eb else 0)) else (if j < 595 then (if j = 594 then 0x800016fa5f5b517a1ed29a24246f743a5f1 else 0) else (if j = 595 then 0x800017463e690eda86b9996394a764401e7 else 0)))) else (if j < 659 then (if j < 597 then (if j = 596 then 0x800017da6562d598829c9b64d4af4b3e9e6 else 0) else (if j < 598 then (if j = 597 then 0x8000179e635a59281ab29be4c49f523b1ee else 0) else (if j = 598 then 0x800017be73501328cef59fa4845f77379e0 else 0))) else (if j < 661 then (if j < 660 then (if j = 659 then 0x800018f1b090a3b60e149e62298a7b4cd57 else 0) else (if j = 660 then 0x800018ddf38966f599dc9c62b96e8151943 else 0)) else (if j < 662 then (if j = 661 then 0x800018b9ae9426750e2ca0e239a6894c13c else 0) else (if j = 662 then 0x800019b19e9ba1e56a0fa1e1e9ae714ad54 else 0))))) else (if j < 672 then (if j < 666 then (if j < 664 then (if j = 663 then 0x800018f59a966185b24ca1a1e99a714b559 else 0) else (if j < 665 then (if j = 664 then 0x80001971bd93648551fea0e2398e7d4d147 else 0) else (if j = 665 then 0x800019a9e79e23b531af9b2269ca734fd49 else 0))) else (if j < 668 then (if j < 667 then (if j = 666 then 0x8000194df29a21256de49ae2c9a6665294e else 0) else (if j = 667 then 0x8000197a1596e4d4c9b29922e9aa6856d3f else 0)) else (if j < 669 then (if j = 668 then 0x800018ae0c96261551bd9622d9ca6c56145 else 0) else (if j = 669 then 0x800018d9a89f24347246a0e229e2744cd3f else 0)))) else (if j < 681 then (if j < 674 then (if j = 672 then 0x8036e08bff36d9b9baf4836b3651ab3433b else 0) else (if j < 676 then (if j = 674 then 0x80375007d5511a2976e2832a9635a037b47 else 0) else (if j = 676 then 0x8035a007a05e9849d2e682e9864db83a72e else 0))) else (if j < 685 then (if j < 682 then (if j = 681 then 0x803860077e6c99d8daf97fe985d59d37b78 else 0) else (if j = 682 then 0x8034e0074a79d9a94adc82292635ab3eb34 else 0)) else (if j < 762 then (if j = 685 then 0x8037a007367b582943067fa8b5edb13776c else 0) else (if j = 762 then 0x803ea3628592a3c7b62d9422e5f7ff01606 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 50 oHint uHint (50+k)) 720 13 := by
  decide +kernel


theorem checked : Rows 50 51 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row050

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
