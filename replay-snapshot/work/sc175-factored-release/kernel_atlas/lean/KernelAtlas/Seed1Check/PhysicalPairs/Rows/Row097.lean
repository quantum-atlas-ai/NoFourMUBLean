import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row097

private def oHint (j : Nat) : Nat := (if j < 636 then (if j < 391 then (if j < 382 then (if j < 380 then (if j = 379 then 0x48cfd3e59fffe402ea642a3977a72320a12 else 0) else (if j < 381 then (if j = 380 then 0x478fe3d9c6ffe402de432a79a7632c25205 else 0) else (if j = 381 then 0x4c4e7419ddffe641525a27fc2732ff29e0c else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x504c235de2ffe1226e8f29be475ae41be2b else 0) else (if j = 383 then 0x4bce23bdfeffe4220e462abbc7170e29602 else 0)) else (if j < 390 then (if j = 389 then 0x44d233998effe2842a5530b577ff601d1f4 else 0) else (if j = 390 then 0x46108369a8ffe234324a31f6c7c7631d9e4 else 0)))) else (if j < 394 then (if j < 392 then (if j = 391 then 0x46d08379d1ffe592864f2cb857933f249f2 else 0) else (if j < 393 then (if j = 392 then 0x45d182f5a7ffe493be6134752813751ddcd else 0) else (if j = 393 then 0x451193d5aeffe6f2fa2b2ff597d37a26dbf else 0))) else (if j < 396 then (if j < 395 then (if j = 394 then 0x4a0e73ad8dffe30376712c39c7d7361a9fd else 0) else (if j = 395 then 0x4b0f538d9dffe4d2ae7f2db8b7eb371d5f7 else 0)) else (if j < 397 then (if j = 396 then 0x4a4e72e5ccffe033de7b2f39d7b32a18210 else 0) else (if j = 397 then 0x41cd738204ffe5827e1f243b47476e1e5e3 else 0))))) else (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0x4cef8dbebd5c4129f1f7693400060370733 else 0) else (if j < 638 then (if j = 637 then 0x4c6bdca2b16f801986266430f106156c73a else 0) else (if j = 638 then 0x5af23e9ac648c76b0d5c7bb1f005cd81af9 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x51713e32df47864a49a16db3f005eb75724 else 0) else (if j = 640 then 0x4c6d4d42e062c01a51d36770e0b6076db47 else 0)) else (if j < 642 then (if j = 641 then 0x46ab9c6ac06b80191e4b5cf1f0e61f6735b else 0) else (if j = 642 then 0x4a2b0c1ab46fc019165d60b0d14a2068341 else 0)))) else (if j < 707 then (if j < 644 then (if j = 643 then 0x49a89b6ab17a4018c2755d2eb1d6286674e else 0) else (if j < 645 then (if j = 644 then 0x4ca80b26ad7e0018a2845f6dc23e2967338 else 0) else (if j = 645 then 0x50708de2d256813a71d27072d005f972b29 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x4d2b6c7e87700019625b653160f61d71b19 else 0) else (if j = 708 then 0x4f260aaa95828018b6a0612c42962e6d31a else 0)) else (if j < 710 then (if j = 709 then 0x4a683b36887b4018aaa95e2f31c22e6bf2f else 0) else (if j = 710 then 0x41e5b836ca8580166b8a516f520e3a60378 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 220 then (if j < 158 then (if j < 142 then (if j < 120 then (if j < 118 then (if j < 117 then (if j = 116 then 0x803ff5b78d2f1eb682ab44ba822a8283e0e else 0) else (if j = 117 then 0x803ff3cb503add48d6b44a3a72128383dfc else 0)) else (if j < 119 then (if j = 118 then 0x803ff503591c5ed816f04879f2867e841f3 else 0) else (if j = 119 then 0x803ff3d3893622d7ce774c38e2327384213 else 0))) else (if j < 139 then (if j < 127 then (if j = 120 then 0x803ff54b9f3622d805f44639a1e68284e23 else 0) else (if j = 127 then 0x803ff3df6d176808da764eb7d2966d85a00 else 0)) else (if j < 140 then (if j = 139 then 0x800017fe40881aa8bdc6862976fa37679bd else 0) else (if j = 140 then 0x8000188e718d98e8698c8869d71619659cb else 0)))) else (if j < 147 then (if j < 144 then (if j < 143 then (if j = 142 then 0x8000176a60979417b2348bab5a115a521fc else 0) else (if j = 143 then 0x8000168e468ad458fa6a8b2b7a5d444f208 else 0)) else (if j < 146 then (if j = 144 then 0x800018e65a879607e1f78a2a975a1c599d4 else 0) else (if j = 146 then 0x8000186e5c96179775da89ea9772175d9c4 else 0))) else (if j < 151 then (if j < 148 then (if j = 147 then 0x8000182e108fdbf825de896917263e66da5 else 0) else (if j = 148 then 0x8000181a3b905c5779d889aa172626669ac else 0)) else (if j < 157 then (if j = 151 then 0x800017c62b90945852488e2a9a295d4f9fd else 0) else (if j = 157 then 0x8000164a4348621832e25d6a94c26f9e1ca else 0))))) else (if j < 200 then (if j < 168 then (if j < 163 then (if j < 162 then (if j = 158 then 0x8000153e465aa428ee895eaa649e799a1d6 else 0) else (if j = 162 then 0x8000158e5f59e2e82aa45e6ab4a26d9adda else 0)) else (if j < 165 then (if j = 163 then 0x800015e2235b6407dac7612994ba699b9dc else 0) else (if j = 165 then 0x80001a12613fdd27926072ea04be2e901f3 else 0))) else (if j < 197 then (if j < 196 then (if j = 168 then 0x8000197ac724df0776737829743a2e939f8 else 0) else (if j = 196 then 0x800016da8e9c0fd8e20d8aabca754d525ee else 0)) else (if j < 199 then (if j = 197 then 0x800015e2589f97c8860f88eb3a5d42585f7 else 0) else (if j = 199 then 0x8000152e579155ba2a31896baaad2b551fa else 0)))) else (if j < 216 then (if j < 204 then (if j < 201 then (if j = 200 then 0x800016321891d9b9063a8aea8a514156204 else 0) else (if j = 201 then 0x800016fe84819139a23a8cac7a3d494f1f6 else 0)) else (if j < 205 then (if j = 204 then 0x8000163e2c7ed39a8e738c6b4aa5374d207 else 0) else (if j = 205 then 0x800017d27c8d0ff8d6238e2bba255c4e9f1 else 0))) else (if j < 218 then (if j < 217 then (if j = 216 then 0x800019f645735cc84990826215565aaad7a else 0) else (if j = 217 then 0x80001a6e57631f88996080e2552663aed6e else 0)) else (if j < 219 then (if j = 218 then 0x80001b4e2a711c57cd8386a1d5625eacd5e else 0) else (if j = 219 then 0x80001b724c7dd9a7955d89e2653661a9d59 else 0)))))) else (if j < 292 then (if j < 243 then (if j < 224 then (if j < 222 then (if j < 221 then (if j = 220 then 0x80001c5291691e67b8dd8a6334ba72add47 else 0) else (if j = 221 then 0x80001992a75e2138196080e2c4fa5cac182 else 0)) else (if j < 223 then (if j = 222 then 0x800019f2ba4da3e87d347ee304ca67b0176 else 0) else (if j = 223 then 0x80001b36b84add5901387fa2e4d65cb496d else 0))) else (if j < 227 then (if j < 226 then (if j = 224 then 0x80001b46895f1808c1768262451e50b1574 else 0) else (if j = 226 then 0x80001b3ae0525dc88d0482a2e49a5eb3571 else 0)) else (if j < 242 then (if j = 227 then 0x80001baec26319183d2286e1b4ba56b2d76 else 0) else (if j = 242 then 0x80001aa2374c1f568a5472aa64fe2d8c5ee else 0)))) else (if j < 252 then (if j < 247 then (if j < 244 then (if j = 243 then 0x80001a129d429e16e63474e974b621911fe else 0) else (if j = 244 then 0x8000199282482026ae46746994c62f8edf5 else 0)) else (if j < 249 then (if j = 247 then 0x80001ace913462360e3d7629a4a629909f3 else 0) else (if j = 249 then 0x80001a62e92e1da64a5479a9b43a179260b else 0))) else (if j < 259 then (if j < 254 then (if j = 252 then 0x80001a921348a1e76a287068f5263491de6 else 0) else (if j = 254 then 0x80001b95f536a1671a6971aaa4ee388eddc else 0)) else (if j < 264 then (if j = 259 then 0x80001c324b3621054667746a04aa20909ff else 0) else (if j = 264 then 0x80001c1a5e379fe4ae8c74a9744a169760d else 0))))) else (if j < 588 then (if j < 524 then (if j < 522 then (if j < 520 then (if j = 292 then 0x803ffbe18097604a64903364f995e75bf27 else 0) else (if j = 520 then 0x8031f393ff8359a9812392b16861d46153d else 0)) else (if j < 523 then (if j = 522 then 0x80337447ff839be928e79432a891c16052e else 0) else (if j = 523 then 0x8034537bff801c092d2494f41899c45ed14 else 0))) else (if j < 526 then (if j < 525 then (if j = 524 then 0x8034d367ff8edd2895009533e86dbc5fd25 else 0) else (if j = 525 then 0x8033a37fff86198925369573088dd15f517 else 0)) else (if j < 587 then (if j = 526 then 0x8036e42fff895e1854e796f578a5b4604fc else 0) else (if j = 587 then 0x800a565a4d77e01ffc3a962596aa8d7ad32 else 0)))) else (if j < 601 then (if j < 593 then (if j < 592 then (if j = 588 then 0x800016da5454ee7ec4079be7b5af007bcc0 else 0) else (if j = 592 then 0x80001805c769a76ae95f95e52576fc808fb else 0)) else (if j < 600 then (if j = 593 then 0x8000177a2d69abcdbc20996575b2df814f8 else 0) else (if j = 600 then 0x8036434fff929d58211397356891b55d10c else 0))) else (if j < 606 then (if j < 605 then (if j = 601 then 0x8038443bff855ff7ecf0977819059b5bce2 else 0) else (if j = 605 then 0x8039c373ff946156e90d977998cd965c0d9 else 0)) else (if j < 682 then (if j = 606 then 0x8039a3abff9620c710f9987908dd955a4e3 else 0) else (if j < 685 then (if j = 682 then 0x8038f2772b52178ee9b4835785c9d3ffd3d else 0) else (if j = 685 then 0x803893c2e34cd78ec1cb8257a5d5c8ffd46 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 97 oHint uHint (97+k)) 672 14 := by
  decide +kernel


theorem checked : Rows 97 98 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row097

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
