import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row075

private def oHint (j : Nat) : Nat := (if j < 489 then (if j < 211 then (if j < 207 then (if j < 102 then (if j = 99 then 0x449026ae08ffc3d25f6bc19d44ca7b04b75 else 0) else (if j < 103 then (if j = 102 then 0x49cfa5f639ffc192c770b61db5825f04789 else 0) else (if j = 103 then 0x4e8ef6de31ffc1d2e336b25f25466806780 else 0))) else (if j < 209 then (if j < 208 then (if j = 207 then 0x6ace85570b90c3898ec990f130063650332 else 0) else (if j = 208 then 0x690f65defd8b06293eb88cb120062757f33 else 0)) else (if j < 210 then (if j = 209 then 0x708d94ab2599813972e296724006454871a else 0) else (if j = 210 then 0x6f0e25331991844906d68ff2c006334fb21 else 0)))) else (if j < 214 then (if j < 212 then (if j = 211 then 0x718c950f018e84599ede8eb2f006404633c else 0) else (if j < 213 then (if j = 212 then 0x72cce523098c46690adf86f460062c4e339 else 0) else (if j = 213 then 0x78cc349b2596c1c90302933480064e42313 else 0))) else (if j < 487 then (if j < 292 then (if j = 214 then 0x7c8ae537128c8178f72482b5e0064b40749 else 0) else (if j = 292 then 0x8b84d30f3d93c3797b2483bbf0066517b6c else 0)) else (if j < 488 then (if j = 487 then 0xba1fa8556cffe5e574d9429cb8576152e68 else 0) else (if j = 488 then 0xb95f883d7affe57584d2431ba86f6758a54 else 0))))) else (if j < 496 then (if j < 492 then (if j < 490 then (if j = 489 then 0xbb21082966ffe5459ce73fdd08236652a76 else 0) else (if j < 491 then (if j = 490 then 0xbc60b82d42ffe8d5f4bc431c1867724fa68 else 0) else (if j = 491 then 0xb9e0e7816cffe6b5e8e243db983b7554e5f else 0))) else (if j < 494 then (if j < 493 then (if j = 492 then 0xbae117dd67ffe4757113409be82b7759657 else 0) else (if j = 493 then 0xbde1a82940ffe785a8e83edc08537f53665 else 0)) else (if j < 495 then (if j = 494 then 0xbd2177b540ffe6d5a512411c28378052e61 else 0) else (if j = 495 then 0xbc6077b143ffe885d8e8445b38837f5364e else 0)))) else (if j < 500 then (if j < 498 then (if j < 497 then (if j = 496 then 0xbee0484d33ffe7c56cf940dbe88b7e52a54 else 0) else (if j = 497 then 0xbbe087a948ffe785e4f1445a687f875923e else 0)) else (if j < 499 then (if j = 498 then 0xbce2d78924ffe8f620f6425c3817824e672 else 0) else (if j = 499 then 0xbfa227f908ffe975e4fe40dc883b864ce6d else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0xbd6217112affe9262908445ad84b9452251 else 0) else (if j = 501 then 0xbee2078910ffeae638e5431ad8739350257 else 0)) else (if j < 510 then (if j = 502 then 0xbfe217b907ffe885e120411b38539654e49 else 0) else (if j = 510 then 0xcbe55376a4267ffb9d0634ed104bccc516b else 0))))))

private def uHint (j : Nat) : Nat := (if j < 544 then (if j < 320 then (if j < 257 then (if j < 245 then (if j < 167 then (if j < 165 then (if j < 145 then (if j = 110 then 0x80001722387de2b7dde18f9de62e7d70e1c else 0) else (if j = 145 then 0x8034dd69de7d5824fa1fffdf95421a5015d else 0)) else (if j < 166 then (if j = 165 then 0x80001978c57463b8aeab866533aea376e2c else 0) else (if j = 166 then 0x800017b550686529228d7c24f43a9f7ba27 else 0))) else (if j < 242 then (if j < 168 then (if j = 167 then 0x800015f18c7465b9ee587b24547e9d83609 else 0) else (if j = 168 then 0x800014aa095f673a1a5c732414da9f87604 else 0)) else (if j < 244 then (if j = 242 then 0x80001b607873e30792d08b65a35eaa6f63b else 0) else (if j = 244 then 0x800017b5317724e8ea847fe4e436a279a20 else 0)))) else (if j < 252 then (if j < 247 then (if j < 246 then (if j = 245 then 0x800019ecfb69e31832aa826564029c75631 else 0) else (if j = 246 then 0x8000167de458e629466c756494ce9880617 else 0)) else (if j < 250 then (if j = 247 then 0x800016c9936b66293a637924b496a27de16 else 0) else (if j = 250 then 0x800016e5a0622649965d7724948e9c81e15 else 0))) else (if j < 254 then (if j < 253 then (if j = 252 then 0x80001908c27425f9128d81a523d6a879e26 else 0) else (if j = 253 then 0x8007ce400161e3271eec9264e3869c6b23c else 0)) else (if j < 255 then (if j = 254 then 0x80001ae84f6ee58892c486a5835ab673237 else 0) else (if j < 256 then (if j = 255 then 0x8000198cd1682648ee907f6543eaaa78e2a else 0) else (if j = 256 then 0x80001d482267a28732fd8ea60312b26ba41 else 0)))))) else (if j < 277 then (if j < 272 then (if j < 260 then (if j < 258 then (if j = 257 then 0x800cbf780158a3366aef956404228d6962d else 0) else (if j = 258 then 0x80001b88576265d872c98425a376b772239 else 0)) else (if j < 263 then (if j = 260 then 0x8006cf64015ce2765af691e513aea667238 else 0) else (if j = 263 then 0x80001cc8745464f78ad98525d38aac6fa41 else 0))) else (if j < 275 then (if j < 274 then (if j = 272 then 0x8000152e6ba480df41d8a764f6a2277715d else 0) else (if j = 274 then 0x800016fa58914e7b9dd49b65577df37dd6f else 0)) else (if j < 276 then (if j = 275 then 0x800015b2719407ce05d2a3e5a6be0b7a16d else 0) else (if j = 276 then 0x80039552659f802ffdc2a8e4965a217557d else 0)))) else (if j < 311 then (if j < 309 then (if j < 280 then (if j = 277 then 0x8000174a7c8ac6ddbda8a32596d9e87ed7b else 0) else (if j = 280 then 0x800016765894cbbd15b4a0e5d71df87857a else 0)) else (if j < 310 then (if j = 309 then 0x800016427886caedc1bca46626a9f47a97e else 0) else (if j = 310 then 0x80001742628291fbe9a99ee6572ddb7a58a else 0))) else (if j < 314 then (if j < 312 then (if j = 311 then 0x800018ba77804d3d453a8ea64765ad91193 else 0) else (if j = 312 then 0x800017063f8ed4cb81979aa5a78dde7b589 else 0)) else (if j < 316 then (if j = 314 then 0x803285724988d24ffd10bf5a2672a947dfa else 0) else (if j < 317 then (if j = 316 then 0x803d151a0f9194cffd0dd8983666e42b9ed else 0) else (if j = 317 then 0x8038c4b60d95548ffd1ecd98e672c93ade7 else 0))))))) else (if j < 457 then (if j < 328 then (if j < 324 then (if j < 322 then (if j < 321 then (if j = 320 then 0x803d141a368b945ffd45d39716d6e6311de else 0) else (if j = 321 then 0x803ff4f9de96d85e1d6dd8d7d702e9299cf else 0)) else (if j < 323 then (if j = 322 then 0x803ff415db9ed66f096cdad726d2f22d1c5 else 0) else (if j = 323 then 0x803cc54a1c9b528ffcefd2985676f92f9d8 else 0))) else (if j < 326 then (if j < 325 then (if j = 324 then 0x803973ce1897d57ffd34ca1896c6ce3c9d7 else 0) else (if j = 325 then 0x803ff4824894508fe138d59646d7152c5c6 else 0)) else (if j < 327 then (if j = 326 then 0x803ff541d7a1164cd9a9d517771efb305af else 0) else (if j = 327 then 0x803ff41dc2aa15be7185d61796f2ff311ac else 0)))) else (if j < 417 then (if j < 331 then (if j < 330 then (if j = 328 then 0x803c44ee20a0d09ffd0bce97f68b01361c6 else 0) else (if j = 330 then 0x8033146a4394143ffd08b85a46caad4d5e1 else 0)) else (if j < 416 then (if j = 331 then 0x803ff581eea852de0550d19816eb182d9ae else 0) else (if j = 416 then 0x803ff3f2019ed62d61bed016e796fe329a2 else 0))) else (if j < 419 then (if j < 418 then (if j = 417 then 0x803ff3b2319f104f617ad415e6ff16325af else 0) else (if j = 418 then 0x803b73d65795517ffd3fbed7e756e03e1d4 else 0)) else (if j < 421 then (if j = 419 then 0x803ff37604a9934ff937cf97a7130c305b1 else 0) else (if j < 446 then (if j = 421 then 0x803ff4f21cac0b1cb211b856c7eaf346da7 else 0) else (if j = 446 then 0x8000174d5e7318cb9e97a05ad5a5e18be5b else 0)))))) else (if j < 514 then (if j < 506 then (if j < 504 then (if j < 503 then (if j = 457 then 0x80001689ca78586aa68b9adb75f9dc89a61 else 0) else (if j = 503 then 0x800017816c4e9f1b1ec5a01be5c1d68a25a else 0)) else (if j < 505 then (if j = 504 then 0x800017219457da0baebfa31b1591de8be56 else 0) else (if j = 505 then 0x800015e99a69dbeb56b8a15b259de488660 else 0))) else (if j < 512 then (if j < 511 then (if j = 506 then 0x800016bdde591daa0ab29a1c6619ce88e60 else 0) else (if j = 511 then 0x803ff74f955ea4b20259853d92961941e54 else 0)) else (if j < 513 then (if j = 512 then 0x803ff573d25cef35352493fdc2ae113f225 else 0) else (if j = 513 then 0x803ff8c3575a9460cb9a783c92722644a86 else 0)))) else (if j < 518 then (if j < 516 then (if j < 515 then (if j = 514 then 0x803d490f3a674dc037ff7178c2ba274fa9d else 0) else (if j = 515 then 0x803c79072f595d90075677382336194fa82 else 0)) else (if j < 517 then (if j = 516 then 0x803ff7c7774a2901a67c853c72c6184265b else 0) else (if j = 517 then 0x803ff87f6352275032bc803c9272194327c else 0))) else (if j < 532 then (if j < 519 then (if j = 518 then 0x803ff74b9560add0fa0189bc928a1145252 else 0) else (if j = 519 then 0x803b5963245d550007c06fb6033e2054ea2 else 0)) else (if j < 536 then (if j = 532 then 0x803ff08fe49323d7fd715ee9d9b6552d66b else 0) else (if j < 543 then (if j = 536 then 0x803ff27782a99f0679ab3d6aeab60e48e7c else 0) else (if j = 543 then 0x803ff0efae8224987da55ce96a425b29262 else 0)))))))) else (if j < 637 then (if j < 585 then (if j < 562 then (if j < 549 then (if j < 547 then (if j < 545 then (if j = 544 then 0x803ff09ba68f66c8896653aaca42362fa7a else 0) else (if j = 545 then 0x803ff10f169c69a69df04ea98b1a263725f else 0)) else (if j < 548 then (if j = 547 then 0x803ff213cb94a1f6e58655e90a126232266 else 0) else (if j = 548 then 0x803ff2630a9de745521c46689b66313f651 else 0))) else (if j < 552 then (if j < 550 then (if j = 549 then 0x803ff0db76a5270665b550aa6a663c37a5f else 0) else (if j = 550 then 0x803ff073ee8e60781dae5d2a29ea692ca50 else 0)) else (if j < 553 then (if j = 552 then 0x803ff2ab8683224761c753687aae682e65c else 0) else (if j = 553 then 0x803ff32b509320b63dfc4728db165539e52 else 0)))) else (if j < 567 then (if j < 565 then (if j < 563 then (if j = 562 then 0x800018862a9e98192971abe2a869a386154 else 0) else (if j = 563 then 0x800017ce01ac9a697957b361b859a487543 else 0)) else (if j < 566 then (if j = 565 then 0x800017c23ba91a69852bb162a85d9886949 else 0) else (if j = 566 then 0x800016fe59a7599a252ab1e318519c88538 else 0))) else (if j < 571 then (if j < 568 then (if j = 567 then 0x800018aa769f9479c129ab23e8998b87947 else 0) else (if j = 568 then 0x8000174e77ae1879fcf8b16388958888138 else 0)) else (if j < 572 then (if j = 571 then 0x8000173e13bd1ac9452fb52198ad9587937 else 0) else (if j < 573 then (if j = 572 then 0x800017ce04aeda18ad85aee138a1a786949 else 0) else (if j = 573 then 0x800017fa19b59a28c542b261c8b59584d48 else 0)))))) else (if j < 627 then (if j < 597 then (if j < 594 then (if j < 589 then (if j = 585 then 0x803ff6d3786a8d552f0b86fe6202333b262 else 0) else (if j = 589 then 0x803ec7eb437483f2cfff7bfc51ea344428c else 0)) else (if j < 596 then (if j = 594 then 0x803ff7bf61569b722f177f7d32621f42674 else 0) else (if j = 596 then 0x803d28634966dbe0074a7b3a12a61b4c682 else 0))) else (if j < 621 then (if j < 598 then (if j = 597 then 0x803ff7e3675aa3c026f680bc324e1747679 else 0) else (if j = 598 then 0x803fd94b3456924007fe717a624a2e4a6ae else 0)) else (if j < 626 then (if j = 621 then 0x800018ea6d44e4e54a9ebee942c2993365c else 0) else (if j = 626 then 0x800018564a5160e622b9bc27d2c68f3a66b else 0)))) else (if j < 631 then (if j < 629 then (if j < 628 then (if j = 627 then 0x8000182a45551cc7d68ebf6742fe863ce59 else 0) else (if j = 628 then 0x800018e65a326605a6d2bf2762969e32283 else 0)) else (if j < 630 then (if j = 629 then 0x800017b2484adcc852b4c1a672de8d3aa68 else 0) else (if j = 630 then 0x80001922803b22449702a9e862ea6548e91 else 0))) else (if j < 634 then (if j < 632 then (if j = 631 then 0x800019be8729a4a53ecaada8630e6a43a88 else 0) else (if j = 632 then 0x800017de694c1c86d6f0a766f33e5253289 else 0)) else (if j < 635 then (if j = 634 then 0x80001c8a55499c555a4ce822d4422e421ee else 0) else (if j < 636 then (if j = 635 then 0x80001c8e34481e756250e4a204363f429f7 else 0) else (if j = 636 then 0x803ff8a5b174b55984a65ba5c90eab33a76 else 0))))))) else (if j < 697 then (if j < 645 then (if j < 641 then (if j < 639 then (if j < 638 then (if j = 637 then 0x803ff8e95e87b01a7cb559a5f8c2aa33691 else 0) else (if j = 638 then 0x803ff88dea623a99f4505ea3a8b6d03367b else 0)) else (if j < 640 then (if j = 639 then 0x803ff88de26379c9cc6761e55936ae30261 else 0) else (if j = 640 then 0x803ff94d797830ab3c88606558c6b52fe83 else 0))) else (if j < 643 then (if j < 642 then (if j = 641 then 0x803ff8e95c87ef5a64c76167796e882de68 else 0) else (if j = 642 then 0x803ff9554b7fed4a0d165d6779069a30e75 else 0)) else (if j < 644 then (if j = 643 then 0x803ff94cfe95294b01125e27d912892fa82 else 0) else (if j = 644 then 0x803ff97cf18e279ab95e5be7d892a030a91 else 0)))) else (if j < 692 then (if j < 689 then (if j < 688 then (if j = 645 then 0x803ff945a3667459ecbf57e518bebe36e84 else 0) else (if j = 688 then 0x80001e122245de147a4af1a233da423f1e3 else 0)) else (if j < 691 then (if j = 689 then 0x80001c8a47491ca5aa42e722a43a3941deb else 0) else (if j = 691 then 0x80001c06574e9b956e5de422c43631439f9 else 0))) else (if j < 694 then (if j < 693 then (if j = 692 then 0x80001bfa514b1a860a5ce52294423a41df2 else 0) else (if j = 693 then 0x80001d9a1c40dd755254ede20402453e9e9 else 0)) else (if j < 695 then (if j = 694 then 0x80001e6602445f044a59f0e1c3b2513ede8 else 0) else (if j < 696 then (if j = 695 then 0x80001d022a47ddf51256eae223d652401ed else 0) else (if j = 696 then 0x80001cd6314d1d04ea61e7e243f64041df8 else 0)))))) else (if j < 707 then (if j < 701 then (if j < 699 then (if j < 698 then (if j = 697 then 0x80001d3e3340db359e65e762245e28431f5 else 0) else (if j = 698 then 0x80001f89e4385d049a6cfa21a3da40399e0 else 0)) else (if j < 700 then (if j = 699 then 0x80001e19e7441d85026feca193ee4b3e1f6 else 0) else (if j = 700 then 0x80001fe1d5329e943679fd21b37a5837ddb else 0))) else (if j < 704 then (if j < 702 then (if j = 701 then 0x80033ffd8f449fd3f26dece0e3ea55421e6 else 0) else (if j = 702 then 0x80001e3204475c94527af0a213a64c3d1f2 else 0)) else (if j < 705 then (if j = 704 then 0x80001fbdd1399f73a280fae1b34265389e0 else 0) else (if j < 706 then (if j = 705 then 0x80015ffda6389d047292f62193b6523a1e7 else 0) else (if j = 706 then 0x800acffd6345e0542a7bdc60b49a4c4c1e0 else 0))))) else (if j < 746 then (if j < 709 then (if j < 708 then (if j = 707 then 0x803ff8198c8a30a984e25a6679369333a80 else 0) else (if j = 708 then 0x803ff8b1009d646b155e58e778d685336a2 else 0)) else (if j < 745 then (if j = 709 then 0x803ff86d2a99a94a19415fe86982732e66f else 0) else (if j = 745 then 0x80031ffd68421ee43299ee6143b6643d9eb else 0))) else (if j < 748 then (if j < 747 then (if j = 746 then 0x8002affd4646a073daa3ece10376793d5f0 else 0) else (if j = 747 then 0x800dcffd2f48dff4ca7fcf6065024a519eb else 0)) else (if j < 749 then (if j = 748 then 0x800dfffd2e4621e44a8cd26074c259501e3 else 0) else (if j < 751 then (if j = 749 then 0x800d9ffd2146a1948e89cde024ae65509f3 else 0) else (if j = 751 then 0x80114ffd60346314de68c29f952259599f2 else 0)))))))))

private theorem pass000 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 75 oHint uHint (75+k)) 704 4 := by
  decide +kernel


theorem checked : Rows 75 76 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row075

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
