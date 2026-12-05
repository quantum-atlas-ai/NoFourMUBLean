import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row135

private def oHint (j : Nat) : Nat := (if j < 743 then (if j < 147 then (if j < 144 then (if j < 140 then (if j = 139 then 0x5b6e9d66087794ab24bea19793411effe22 else 0) else (if j < 141 then (if j = 140 then 0x5bf07df21678938aecaba05a02c10cffe33 else 0) else (if j = 141 then 0x5e6f3dee0e76144a48d89b1ae30105ffe2f else 0))) else (if j < 145 then (if j = 144 then 0x582efd65f77ed35b64bbaa9752d514ffe27 else 0) else (if j < 146 then (if j = 145 then 0x53ae2d95d880562a84d7af5752d0f7ffe32 else 0) else (if j = 146 then 0x59af3de5fb7e535a88cfa41a029d03ffe36 else 0)))) else (if j < 150 then (if j < 148 then (if j = 147 then 0x58adddb1e17c157a70e3a69982fcf9ffe26 else 0) else (if j < 149 then (if j = 148 then 0x58aebde1fb7896d9c8dfa219f2f8eeffe3c else 0) else (if j = 149 then 0x55af9e25e380d43a58d1abdad258e5ffe39 else 0))) else (if j < 741 then (if j = 150 then 0x552e0df9c681146a2102abda0288ecffe33 else 0) else (if j < 742 then (if j = 741 then 0x5993e753608a1912a67068e5b38522833ff else 0) else (if j = 742 then 0x5fd2d77b3888d8f262a55fa633b93581bff else 0))))) else (if j < 756 then (if j < 753 then (if j < 744 then (if j = 743 then 0x5c92a75b5e8e59927e6164a6136124873ff else 0) else (if j < 752 then (if j = 744 then 0x5c12d7bb4b8818c1e6a76365839d34827ff else 0) else (if j = 752 then 0x5f1316cf5a8e9a130e5c636723951d833ff else 0))) else (if j < 754 then (if j = 753 then 0x5f12e69776925b6366146367338913867ff else 0) else (if j < 755 then (if j = 754 then 0x61d295d778969a73ae2f6328b36d1282fff else 0) else (if j = 755 then 0x6691a6c33f959912de7a5aa873852e833ff else 0)))) else (if j < 759 then (if j < 757 then (if j = 756 then 0x6551c63358951a5312675f29436d19827ff else 0) else (if j < 758 then (if j = 757 then 0x5e9296977093d92306506667b33918853ff else 0) else (if j = 758 then 0x5e52c757468c574272aa64a6c3653180fff else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x6191c6fb4f8f98628a9362a8433d2183bff else 0) else (if j = 760 then 0x6611d6276a961ba38e1f5ba8b3a11b84fff else 0)) else (if j < 762 then (if j = 761 then 0x6351c5ff8c99dc33a1eb6068c36110877ff else 0) else (if j = 762 then 0x6b50d5737e9a9a442617572a73752183fff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 440 then (if j < 281 then (if j < 252 then (if j < 187 then (if j < 172 then (if j < 166 then (if j = 165 then 0x80001d04d85fe0d73e88a298363a1a7be5a else 0) else (if j = 166 then 0x80001cbd0759a1a722819e97a646267c262 else 0)) else (if j < 184 then (if j = 172 then 0x803fffbd265ee2431a7e4d2e790521a29f3 else 0) else (if j < 186 then (if j = 184 then 0x803ffce54d56a235b68a553347d1078fa3d else 0) else (if j = 186 then 0x803ffc61416b210556925af1a7f4eb9da1c else 0)))) else (if j < 202 then (if j < 195 then (if j = 187 then 0x803ffc10c9756175e2cb5bb3a7a50198a0a else 0) else (if j = 195 then 0x803ff49ea9c058e9793f7ae4b3698b7bb7c else 0)) else (if j < 242 then (if j = 202 then 0x803ff4d287ded1ba4d1b7e2563318b79377 else 0) else (if j < 245 then (if j = 242 then 0x80001e4c9d63e205caa9a1d91602227a65a else 0) else (if j = 245 then 0x80001ee8d94de0666293a1d6f662217f251 else 0))))) else (if j < 266 then (if j < 255 then (if j < 254 then (if j = 252 then 0x80001d48ad612467665aa2d77642257ce55 else 0) else (if j = 254 then 0x80001f043c59a416baa8a217e6062b7a263 else 0)) else (if j < 259 then (if j = 255 then 0x80001f20804de4c72a65a356165e2a7fa51 else 0) else (if j < 261 then (if j = 259 then 0x80001e1cee5aa3a576879e97a61e487b64e else 0) else (if j = 261 then 0x80001f0cf345a2469e65a115a6962981e4b else 0)))) else (if j < 268 then (if j < 267 then (if j = 266 then 0x803ff63ed4aadab950f073e523a17e79797 else 0) else (if j = 267 then 0x803ff5febca61a19593472a6e3695e81f8e else 0)) else (if j < 269 then (if j = 268 then 0x803ff57eacc7154a050276a6e325677fb8c else 0) else (if j < 271 then (if j = 269 then 0x803ff69a87b4561a39127aa603896c7778d else 0) else (if j = 271 then 0x803ff4fa6eb45a8a45467b25f3455b82784 else 0)))))) else (if j < 310 then (if j < 288 then (if j < 285 then (if j < 284 then (if j = 281 then 0x8000151d42a92088e68d58a1182dc9cc98a else 0) else (if j = 284 then 0x80001549b1a9aaa5be3e62e3e88d80c0995 else 0)) else (if j < 286 then (if j = 285 then 0x8000167dbea32b04be3964a2c88194bada5 else 0) else (if j < 287 then (if j = 286 then 0x803ff41a9febd36ae4be7ae5e2ed777fb87 else 0) else (if j = 287 then 0x803ff52a48d193cb11267e26b30d5e7ff7f else 0)))) else (if j < 290 then (if j < 289 then (if j = 288 then 0x803ff4a29fd358aa58cb7ca413518878f8f else 0) else (if j = 289 then 0x803ff59a6fed8f7b24b57fe543318276386 else 0)) else (if j < 292 then (if j = 290 then 0x803ff6ae6fc6d38b14ce7a275331517c398 else 0) else (if j < 306 then (if j = 292 then 0x803a5ffd8f6c5718493aebdf08b56040dca else 0) else (if j = 306 then 0x802e96b20478401e72d99023f5e1159e681 else 0))))) else (if j < 317 then (if j < 313 then (if j < 312 then (if j = 310 then 0x80001571fd9d25e70e1366a3f88987be187 else 0) else (if j = 312 then 0x80001525cea967d6fe08622408a989c0d82 else 0)) else (if j < 314 then (if j = 313 then 0x8009f4a6798fa31fcc016861282ddfb558c else 0) else (if j < 315 then (if j = 314 then 0x8003250a768f26ee80016622c889d9b456e else 0) else (if j = 315 then 0x800e447e8d8ae0cffc246c218821e1acd98 else 0)))) else (if j < 398 then (if j < 318 then (if j = 317 then 0x8000152e4697a98ca84f64a258d9e5b3d5e else 0) else (if j < 329 then (if j = 318 then 0x800614726f91e80ebc01672258a5e0b3d67 else 0) else (if j = 329 then 0x8008e4f67c8de6de94016962a889dcae578 else 0))) else (if j < 402 then (if j = 398 then 0x8035f5c95aa218c62f9567d6f605f85e7ff else 0) else (if j < 415 then (if j = 402 then 0x8036550974965a56d79b6b165615fe5b7ff else 0) else (if j = 415 then 0x8000160a5d53e629820d51683532399c643 else 0))))))) else (if j < 611 then (if j < 516 then (if j < 482 then (if j < 478 then (if j < 477 then (if j = 440 then 0x803ff629d3ca5ba476a198e1f28172cda3a else 0) else (if j = 477 then 0x803616613c9399e6db8e68166639f65dfff else 0)) else (if j < 479 then (if j = 478 then 0x803685f94b939bc68b8d68564631f75e7ff else 0) else (if j < 481 then (if j = 479 then 0x8035e5655692d8e77b9e6c566629f85a7ff else 0) else (if j = 481 then 0x803705bd32a4998683966956f611f25dfff else 0)))) else (if j < 484 then (if j < 483 then (if j = 482 then 0x8036c640f7931ca74f956a969631e75f3ff else 0) else (if j = 483 then 0x8036a5a56879dcd7bf906b954669ff5a3ff else 0)) else (if j < 485 then (if j = 484 then 0x803665f134851aa7f39b6c15d659f75a7ff else 0) else (if j < 511 then (if j = 485 then 0x8036d52128975bc76fa16d56b619ec5c3ff else 0) else (if j = 511 then 0x800017c982945ae63efd81d77881e956321 else 0))))) else (if j < 592 then (if j < 584 then (if j < 518 then (if j = 516 then 0x8000181165875ee5673281175849ee54f35 else 0) else (if j = 518 then 0x80001819859262f51ab8841828b1ee55b00 else 0)) else (if j < 586 then (if j = 584 then 0x8000158d77b14b0d62527ed79891e657321 else 0) else (if j < 591 then (if j = 586 then 0x80001749689a1938a69f82982889e853b1b else 0) else (if j = 591 then 0x800017ed62942276a68284d8a8b9f0522fd else 0)))) else (if j < 608 then (if j < 594 then (if j = 592 then 0x800016a927a853a84f3d7d160889ff52b3f else 0) else (if j = 594 then 0x800017451d979486dfb37c55e81df352f6b else 0)) else (if j < 609 then (if j = 608 then 0x800018de2482de586d9a99a158fd58839de else 0) else (if j < 610 then (if j = 609 then 0x800019aa077820a895829e6198c954851d0 else 0) else (if j = 610 then 0x800018e6528e9927c5b7992019195f801f0 else 0)))))) else (if j < 642 then (if j < 637 then (if j < 615 then (if j < 612 then (if j = 611 then 0x8000194e4180dba8419f9ba0f8e15c839dd else 0) else (if j = 612 then 0x800018c227955889018c985f691956855f6 else 0)) else (if j < 616 then (if j = 615 then 0x800019fe6a8c98f7318a9da088e1557f5f2 else 0) else (if j < 636 then (if j = 616 then 0x800019ca30865de849559d6188d545841e4 else 0) else (if j = 636 then 0x8000188e907b638609a57c67489d3a89616 else 0)))) else (if j < 639 then (if j < 638 then (if j = 637 then 0x800018fe7985e086798b7e66f8ed4686601 else 0) else (if j = 638 then 0x800018e2a86f27b6dd337825c88d678a215 else 0)) else (if j < 640 then (if j = 639 then 0x8000184e8d6a6917295b766588716790a0c else 0) else (if j < 641 then (if j = 640 then 0x80001942677762f7d94979a5a8d1758b5ec else 0) else (if j = 641 then 0x8000184a547ce3674d9d79e638bd588edf6 else 0))))) else (if j < 654 then (if j < 644 then (if j < 643 then (if j = 642 then 0x800018e6647d9ee62df3802838a53188e02 else 0) else (if j = 643 then 0x800018ee3c855ed749b57de6b8f1548a5e7 else 0)) else (if j < 645 then (if j = 644 then 0x800019625886daa6120883e8c8d52c845f4 else 0) else (if j < 646 then (if j = 645 then 0x800019629074a14619af7ea7988d4786a0d else 0) else (if j = 646 then 0x8000176945a9e7d8cd8a8e998951cf4ced1 else 0)))) else (if j < 708 then (if j < 657 then (if j = 654 then 0x800016a977a821ba917e8a58b941d9516d9 else 0) else (if j < 707 then (if j = 657 then 0x8000168968af981c6d978998e91ddd502e1 else 0) else (if j = 707 then 0x800018128c88a06599e07da888c52486615 else 0))) else (if j < 709 then (if j = 708 then 0x800018e25e8fd9765dfc80e8c9053a82dec else 0) else (if j < 751 then (if j = 709 then 0x800017e654885ea672097da838c93389dfc else 0) else (if j = 751 then 0x8030edc0017d2fb59635605b793f2c6b995 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 135 oHint uHint (135+k)) 640 8 := by
  decide +kernel


theorem checked : Rows 135 136 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row135

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
