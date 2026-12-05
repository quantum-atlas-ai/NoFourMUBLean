import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row091

private def oHint (j : Nat) : Nat := (if j < 636 then (if j < 391 then (if j < 382 then (if j < 380 then (if j = 379 then 0x56ca3341afffe3a1a6d3147df71b0c381f7 else 0) else (if j < 381 then (if j = 380 then 0x544aa359d4ffe371caa4153d76eb1b3d9e3 else 0) else (if j = 381 then 0x5b89d3c9effe657022ba15bff6c2e6429e5 else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x63496365f6f4dfd1c6e41d3ff6fec139604 else 0) else (if j = 383 then 0x59c9b37611ffe330fa98177f46af04419d6 else 0)) else (if j < 390 then (if j = 389 then 0x504cf2dd9cffe25336b51c38976b54355dd else 0) else (if j = 390 then 0x520b32c5afffe1c356a91cb9f75758359c5 else 0)))) else (if j < 394 then (if j < 392 then (if j = 391 then 0x538c531de6ffe5018e9a1afac713393e5cd else 0) else (if j < 393 then (if j = 392 then 0x514d827db6ffe472f6a522f6a79773381ae else 0) else (if j = 393 then 0x50ccf359baffe6c216791df7f7636f4099c else 0))) else (if j < 396 then (if j < 395 then (if j = 394 then 0x588872fd91ffe2b24ee914fea76b1e309e0 else 0) else (if j = 395 then 0x598aa2fdb0ffe47182e21afc376b24355d7 else 0)) else (if j < 397 then (if j = 396 then 0x5849d265deffdf32ead71afd273323301ed else 0) else (if j = 397 then 0x5087d3161dfe64d15a7b0ffff6d35a365b5 else 0))))) else (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0x4f6d3d228865024a4a03666ed0064f8fac9 else 0) else (if j < 638 then (if j = 637 then 0x4daa4c628675c019d63160ecf0aa5888ee8 else 0) else (if j = 638 then 0x5c706e029250882b91657c2cb0061aa0286 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x53aefd8ea551072abdaf6beea0063b962af else 0) else (if j = 640 then 0x4f2c2d16a869001ad9d866ac60424f8fadd else 0)) else (if j < 642 then (if j = 641 then 0x4869dc228c72c019725c58adf0866785f01 else 0) else (if j = 642 then 0x4ba97bda8576c0196e685d2cf0e66584eed else 0)))) else (if j < 707 then (if j < 644 then (if j = 643 then 0x4b671b4285800018fe83592b616e6581305 else 0) else (if j < 645 then (if j = 644 then 0x4de68afe8783c018da8e5baa91da637faf7 else 0) else (if j = 645 then 0x53ee6d52975f029ae5d7706d500644936b3 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x4e29cc2a60768019b26761ad80ae5e8caca else 0) else (if j = 708 then 0x5124ea8e73874018eaa85ee9923a5e82add else 0)) else (if j < 710 then (if j = 709 then 0x4c26cafa5f814018e6b75a6c016e6884ee8 else 0) else (if j = 710 then 0x45640826a28e00166f904f2cd1b67076b2d else 0))))))

private def uHint (j : Nat) : Nat := (if j < 205 then (if j < 157 then (if j < 140 then (if j < 120 then (if j < 117 then (if j = 116 then 0x803ff5f38f2ddf7686902e7321cebdb65ec else 0) else (if j < 118 then (if j = 117 then 0x803ff3eb4c3a9d3916a133b2b1aebfb81da else 0) else (if j = 118 then 0x803ff5275b199f283ae03332e22eb5b4dd2 else 0))) else (if j < 127 then (if j = 120 then 0x803ff5879e36640811cf30b19192bab9e01 else 0) else (if j < 139 then (if j = 127 then 0x803ff3f37114e928ea5f3b30724e9eb69e0 else 0) else (if j = 139 then 0x8000179e2b881ce9ad937f22e692678dd93 else 0)))) else (if j < 144 then (if j < 142 then (if j = 140 then 0x80001832578d1b596558812316a64e8d19e else 0) else (if j < 143 then (if j = 142 then 0x8000171e509cd5e7a2297b6579dd6d6d62a else 0) else (if j = 143 then 0x8000164a38915628d65979658a195c6ae38 else 0))) else (if j < 146 then (if j = 144 then 0x800018724686d898f1be81a416e250811ac else 0) else (if j < 151 then (if j = 146 then 0x800018024495da4879a481a406fa4b85599 else 0) else (if j = 151 then 0x8000177e1c96163842397d64e9e9716aa2c else 0))))) else (if j < 168 then (if j < 163 then (if j < 158 then (if j = 157 then 0x8000163a3e45a0e8a2eb55a5e4f660badc5 else 0) else (if j < 162 then (if j = 158 then 0x800015324157a349329a5625b4b672b75cf else 0) else (if j = 162 then 0x8000158a5a57a1c882b0566604ca63b79d3 else 0))) else (if j < 165 then (if j = 163 then 0x800015ce1f5822e84ad35a2554de5cb6dd4 else 0) else (if j < 167 then (if j = 165 then 0x800019be60409e27fa48642594f651aa9d8 else 0) else (if j = 167 then 0x800018ba7848df285a29662424f654ac1dc else 0)))) else (if j < 199 then (if j < 196 then (if j = 168 then 0x80001946c0255ff7de5b69a4747255b09d9 else 0) else (if j < 197 then (if j = 196 then 0x8000168a7ca111f8ca037965ca455d6de21 else 0) else (if j = 197 then 0x800015a249a45968760577e56a31547262a else 0))) else (if j < 201 then (if j < 200 then (if j = 199 then 0x800014ee4a97578a0e217725ba79426fa30 else 0) else (if j = 200 then 0x800015fa0d979b38ee2a79a4ea19586f635 else 0)) else (if j < 204 then (if j = 201 then 0x800016aa72885349862b7ae66a055f6b625 else 0) else (if j = 204 then 0x800015fa1f86159a665e79a55a5d506923a else 0)))))) else (if j < 292 then (if j < 244 then (if j < 227 then (if j < 221 then (if j = 205 then 0x8000178269929218c2177d65d9f16e6a220 else 0) else (if j < 222 then (if j = 221 then 0x8000197ea55861287967795d44c658c6d9d else 0) else (if j = 222 then 0x800019e6b847a3c8d93a775d94a661cad90 else 0))) else (if j < 242 then (if j = 227 then 0x80001baebc5ed878a528851d949e44c698b else 0) else (if j < 243 then (if j = 242 then 0x80001a3e354e2046fa3b6365d53e50a69d5 else 0) else (if j = 243 then 0x800019ce99439f2756196624f4f246ab1e3 else 0)))) else (if j < 252 then (if j < 247 then (if j = 244 then 0x800019427c49a1171e2e65e5150654a89da else 0) else (if j < 249 then (if j = 247 then 0x80001a828b35e31686226724b4ea50acdd6 else 0) else (if j = 249 then 0x80001a1ee32f1ea6c2386b24f47a3faddeb else 0))) else (if j < 259 then (if j < 254 then (if j = 252 then 0x80001a4a134962d7ce0e61a4956257ab9cd else 0) else (if j = 254 then 0x80001b25fa37a2578a4f61e5a52a5dabdc3 else 0)) else (if j < 264 then (if j = 259 then 0x80001bc24638a1e5d24c6866a50241a59d9 else 0) else (if j = 264 then 0x80001bba4f3b60a54a706ce7b4b633a55d9 else 0))))) else (if j < 526 then (if j < 523 then (if j < 520 then (if j = 292 then 0x803ffd258f802369ec7821e5f83e5a67f0e else 0) else (if j < 522 then (if j = 520 then 0x803163fbff8199694122862f9891d071144 else 0) else (if j = 522 then 0x8032e4bbff821b98e0e68670b8cdbc70d36 else 0))) else (if j < 524 then (if j = 523 then 0x8033b3f7ff7ddbc8e52486f218d9be7091b else 0) else (if j < 525 then (if j = 524 then 0x803423e7ff8d9cf840ff8671f8a9b87152d else 0) else (if j = 525 then 0x803323ffff845918d936873108cdcc7091f else 0)))) else (if j < 587 then (if j < 569 then (if j = 526 then 0x803644bfff879dc7f4e786b328f9ad73906 else 0) else (if j < 574 then (if j = 569 then 0x8000162efa9b15c8dd764619d86dfd94ed6 else 0) else (if j = 574 then 0x8000160af99f1a67d96745db689dfa8aade else 0))) else (if j < 592 then (if j < 588 then (if j = 587 then 0x800616523c73640ffc208ce1264ebc9152b else 0) else (if j = 588 then 0x8000171a2852f21d504d8a6035971a9a0ed else 0)) else (if j < 600 then (if j = 592 then 0x80001831a6696a196da9885eb5730e9a91d else 0) else (if j = 600 then 0x803583dbff911ce7c51186f348d9b26f915 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 91 oHint uHint (91+k)) 688 4 := by
  decide +kernel


theorem checked : Rows 91 92 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row091

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
