import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row025

private def oHint (j : Nat) : Nat := (if j < 423 then (if j < 233 then (if j < 229 then (if j < 54 then (if j < 52 then (if j = 51 then 0xb7b040db99ab8a4c79a426b7702bff6c225 else 0) else (if j = 52 then 0xbaeeb09f64b3495d3da82d36807fff6f1f9 else 0)) else (if j < 56 then (if j = 54 then 0xbceeb12397b5c7dc559b27f8f007f7785e6 else 0) else (if j = 56 then 0xb6b0a1afbfac8a3b05a21eba2007f96d222 else 0))) else (if j < 231 then (if j < 230 then (if j = 229 then 0x2b22648e747abff35dab1de21d05cc3a361 else 0) else (if j = 230 then 0x26a50396837cbff3a5c11ea40c01ba32fb1 else 0)) else (if j < 232 then (if j = 231 then 0x2ba323ae947f3ff3a1a01ee3fc45c835787 else 0) else (if j = 232 then 0x272313aac77e3ff30d9915a22c59e239f96 else 0)))) else (if j < 237 then (if j < 235 then (if j < 234 then (if j = 233 then 0x256393b2627ffff385d621e14ca1ba37b95 else 0) else (if j = 234 then 0x2ce0e3423e8bbff3f9c72ae19d09b735f5f else 0)) else (if j < 236 then (if j = 235 then 0x26a2837a87873ff359ae1e1f4cf1d93b780 else 0) else (if j = 236 then 0x2ae0e26a2b94fff431de30df5d15b33676a else 0))) else (if j < 240 then (if j < 239 then (if j = 237 then 0x2e5f938a538ffff3a1a627dedda9d43bf37 else 0) else (if j = 239 then 0x262452426185fff411f629632ba5a331bca else 0)) else (if j < 241 then (if j = 240 then 0x262552129e853ff3f1d121e43b41b530bdd else 0) else (if j < 265 then (if j = 241 then 0x20a41232506a39c45aca1ea38bb996313ff else 0) else (if j = 265 then 0x1e24802e898cfff44a2818a25bfdb22f7fe else 0)))))) else (if j < 432 then (if j < 427 then (if j < 425 then (if j < 424 then (if j = 423 then 0x49e5786acd00612a6e797172a9285363ed3 else 0) else (if j = 424 then 0x4c2488aabd00615aae65777059105a692cb else 0)) else (if j < 426 then (if j = 425 then 0x4ba5886eb300618a7e8971b2f92861642be else 0) else (if j = 426 then 0x426329127c005e6b8a8574723904296a2ea else 0))) else (if j < 429 then (if j < 428 then (if j = 427 then 0x3f23691a70005d8bd68b747389040e67afa else 0) else (if j = 428 then 0x42a1898678005d5bc66c7beff8fc1a6e6f0 else 0)) else (if j < 430 then (if j = 429 then 0x47e3590a7c00600b467f763129004b6b6ce else 0) else (if j < 431 then (if j = 430 then 0x446379266d005f1b9a83763278fc2c69ade else 0) else (if j = 431 then 0x3fa0a9c635051c7c866b7ef008b40173af8 else 0))))) else (if j < 436 then (if j < 434 then (if j < 433 then (if j = 432 then 0x3be0f9ba1b01dc2c76a275f338c8016fef4 else 0) else (if j = 433 then 0x43de3a661f005c6c627582ae48b4197a2d5 else 0)) else (if j < 435 then (if j = 434 then 0x3f5eca4602021b2cae967ef118b40173ee9 else 0) else (if j = 435 then 0x3fdd9a99c8095b5d068682afd860017c2e1 else 0))) else (if j < 438 then (if j < 437 then (if j = 436 then 0x3ede3a19fd1298cce67983ae788c01782fb else 0) else (if j = 437 then 0x3c9e3a05e816983cf68a7f2f4870017aafe else 0)) else (if j < 439 then (if j = 438 then 0x3edbda79912256ad629186ae5810017faf3 else 0) else (if j < 440 then (if j = 439 then 0x431a8ae5b117185d56698e2be82401862dc else 0) else (if j = 440 then 0x4616c96dbd4296ac4e6899a797c0019babc else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 525 then (if j < 313 then (if j < 135 then (if j < 119 then (if j < 116 then (if j = 78 then 0x8000160e006fe428f2446ae3574a378c9e1 else 0) else (if j = 116 then 0x800018ed8f831408a6bebba2783d127b1d5 else 0)) else (if j < 133 then (if j = 119 then 0x800017e1b07f9579969ab8e1b82123801cd else 0) else (if j < 134 then (if j = 133 then 0x800018d1535965b5c7498af0972605525a0 else 0) else (if j = 134 then 0x8000194594682315a2e18d6f3719fc585a5 else 0)))) else (if j < 192 then (if j < 137 then (if j = 135 then 0x800018fd9b63e2460ef289efb71dff595a2 else 0) else (if j = 137 then 0x800018154470e70632f9882f173e10535b3 else 0)) else (if j < 221 then (if j = 192 then 0x800018b9ac60259592ea8d6f971a015759e else 0) else (if j < 227 then (if j = 221 then 0x803ff73e85928e03eb7f992958f82856b45 else 0) else (if j = 227 then 0x803ffa0ad39e42c3f2fc9be5d90c5257f3a else 0))))) else (if j < 366 then (if j < 326 then (if j < 314 then (if j = 313 then 0x8000160a86890dfed9448ee427c13477280 else 0) else (if j = 314 then 0x80001706877e8b1c99e89264a7e91178a80 else 0)) else (if j < 327 then (if j = 326 then 0x800017a649790ff87acd98a58824f47ce5a else 0) else (if j < 331 then (if j = 327 then 0x8000162a1f8b0b2afebb98e5a7e0fc7da5e else 0) else (if j = 331 then 0x800017b24c7f088a4eb29c2587fcee7ce5d else 0)))) else (if j < 418 then (if j < 416 then (if j = 366 then 0x80001875c265a0492a396ce00839aa91651 else 0) else (if j = 416 then 0x8000166668754989d32097e6e7ccd381670 else 0)) else (if j < 421 then (if j = 418 then 0x800205f68778801d22d395255798f47f685 else 0) else (if j < 522 then (if j = 421 then 0x800018363c7c84895b289ee41838d27f66f else 0) else (if j = 522 then 0x800017e6de8656568a0aa7e0f8bd3665654 else 0)))))) else (if j < 765 then (if j < 711 then (if j < 600 then (if j < 526 then (if j = 525 then 0x8000180ee58812f60e45a9e0a8e92261a69 else 0) else (if j = 526 then 0x800018f2b68a5635063faaa129111362662 else 0)) else (if j < 670 then (if j = 600 then 0x800018aa8c9515a50a55a560f949136166f else 0) else (if j < 671 then (if j = 670 then 0x800019c638655fe8e58ba82c05a1be85160 else 0) else (if j = 671 then 0x80001936504e67f9c53ba62bd589d98a146 else 0)))) else (if j < 719 then (if j < 712 then (if j = 711 then 0x800018e60660262981808468645a549ad94 else 0) else (if j = 712 then 0x80001705c97f27d9e1858926448a4b9c19d else 0)) else (if j < 763 then (if j = 719 then 0x80001a50e8c5d5a822128ad44b456191e11 else 0) else (if j < 764 then (if j = 763 then 0x80001bdab61be61941367d2ca39e689dd7e else 0) else (if j = 764 then 0x8004cd2ad20064a8b56d7becb45e4e97985 else 0))))) else (if j < 772 then (if j < 769 then (if j < 768 then (if j = 765 then 0x800a1d4ece0065f8416e78eae4ba559559b else 0) else (if j = 768 then 0x8000193e634de59a0140826a63d25c9f187 else 0)) else (if j < 770 then (if j = 769 then 0x80001aba463e63494190822aa4724799586 else 0) else (if j < 771 then (if j = 770 then 0x8000192a2c5a22e9cd848569446a419c58a else 0) else (if j = 771 then 0x8000179a2a67a5e9d1838427d46a569c993 else 0)))) else (if j < 774 then (if j < 773 then (if j = 772 then 0x80001a5a9d29e509c1677dab43e6689f57b else 0) else (if j = 773 then 0x8000191a7a4a631a415982aab3f650a097e else 0)) else (if j < 775 then (if j = 774 then 0x80001762456864fa695d866824324fa018c else 0) else (if j < 776 then (if j = 775 then 0x8000198a604ba5a921708069943a609a591 else 0) else (if j = 776 then 0x80001aca8a352269896a80abc4224c9bd7f else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 25 oHint uHint (25+k)) 752 6 := by
  decide +kernel


theorem checked : Rows 25 26 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row025

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
