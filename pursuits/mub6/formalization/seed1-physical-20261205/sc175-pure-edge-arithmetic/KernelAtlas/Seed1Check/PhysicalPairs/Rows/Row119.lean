import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row119

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x4d6ac89db7d72a25c0bf399b7a4fff409c3 else 0) else (if j < 405 then (if j = 404 then 0x4eec2885caddaa6574a933dd0a13ff3f9d3 else 0) else (if j = 405 then 0x492af8d9acdba80608bb34db9a97ff3b5d5 else 0))) else (if j < 407 then (if j = 406 then 0x4a2c48e1b2e229b568a82c5d9a87ff3a1df else 0) else (if j < 408 then (if j = 407 then 0x4b2b08f19edbaab588ba325caab3ff3bdc5 else 0) else (if j = 408 then 0x47e9b94186d92885e4d4369adaffff3c1be else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x4ceaa899abe0e785c0d2371d8a33ff3a5cb else 0) else (if j < 411 then (if j = 410 then 0x4dec3871c2e7682574b62f9f59f7ff38de1 else 0) else (if j = 411 then 0x482a59018de56685d0d4315d9aa7ff361d2 else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x46e9190d88e064d654e2391baab7ff37dc9 else 0) else (if j = 413 then 0x42a9299163e3e56630dc311b9b57ff351cb else 0)) else (if j < 415 then (if j = 414 then 0x4929a8cd8bdea77634d3371caaa3ff379c7 else 0) else (if j = 415 then 0x4c2bb879aae32a758cb22edf3a5bff35dd6 else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x2b212b04652ef7446f9699d08373d4007d5 else 0) else (if j < 660 then (if j = 659 then 0x5491a7a79b6a8e85a27c2f2a77b9dc313ff else 0) else (if j = 660 then 0x5b50d84f955c9015b2742f2ce775cd2f3ff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x5e90b80f75690ed536a5322b6721c6397ff else 0) else (if j = 662 then 0x4dd1e7b3ba6ecd14e68e24e98839ee323ff else 0)) else (if j < 664 then (if j = 663 then 0x5391a7979a714c7512ac2d6967c5d637fff else 0) else (if j = 664 then 0x54918807a4660ed51e8929eb17e1da317ff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x515057efbe67cdb57a6722ab87fdfd2c3ff else 0) else (if j < 667 then (if j = 666 then 0x509087ffb9680c254e8c226bb81df02cfff else 0) else (if j = 667 then 0x54d03857b85e4e752a82222d0801e82bbff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x5a4fa8079a634ee5ce702a6cf775e32dfff else 0) else (if j = 669 then 0x5b1067db7f710d14a2c82cea375dcf3d7ff else 0)) else (if j < 671 then (if j = 670 then 0x51d027af7e7dced302ef1d2a9831f235bff else 0) else (if j = 671 then 0x650f37835266d31496d92f2da689d339fff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 235 then (if j < 158 then (if j < 145 then (if j < 140 then (if j < 139 then (if j = 136 then 0x80001646687a53d9fa648c6b5a693a50a05 else 0) else (if j = 139 then 0x8000140e8f4465ca825d47ed74728b8d62f else 0)) else (if j < 144 then (if j = 140 then 0x800014e2b4522519d9ff492d34e6728963a else 0) else (if j = 144 then 0x800015aa7848e1c9927b4c2ca4e6758ca25 else 0))) else (if j < 147 then (if j < 146 then (if j = 145 then 0x800016525141e3d866c04dac74e67a8d21a else 0) else (if j = 146 then 0x80001532825e6378fe424f6c15026389639 else 0)) else (if j < 148 then (if j = 147 then 0x800015223c5465d966744f6c14d6798a629 else 0) else (if j < 157 then (if j = 148 then 0x8000149a8750a838be5d4aecf4a27d8a238 else 0) else (if j = 157 then 0x80001996427fd6d5be7d8cec683de843e04 else 0))))) else (if j < 191 then (if j < 163 then (if j < 162 then (if j = 158 then 0x8000187e318e5a97020e87ea97fa0b4f9f2 else 0) else (if j = 162 then 0x8000190e578fd6f57e588aecd84de344a02 else 0)) else (if j < 189 then (if j = 163 then 0x800018fe159099e57e6c8c2b8839f94a5e8 else 0) else (if j = 189 then 0x800017ce757bd3991e298f6b6a095c4f1f6 else 0))) else (if j < 230 then (if j < 229 then (if j = 191 then 0x800016323a8c9809c2188caa6a7d3e569f5 else 0) else (if j = 229 then 0x80001c4a88515d18c1247de175725ba8596 else 0)) else (if j < 233 then (if j = 230 then 0x80001c0e4b5bdbf9154579e0b5b65fa999a else 0) else (if j < 234 then (if j = 233 then 0x80001c2e137519b86d5d7ea095fe68a4184 else 0) else (if j = 234 then 0x80001ad27d579d78d569792135ae51a75ad else 0)))))) else (if j < 385 then (if j < 274 then (if j < 240 then (if j < 237 then (if j = 235 then 0x80001bfa27799d77fd2380e155c279a057b else 0) else (if j = 237 then 0x80001b0289639f4821307e62058e62a1198 else 0)) else (if j < 272 then (if j = 240 then 0x80001a9a3e5ee069195876e0c5ba63a7da6 else 0) else (if j = 272 then 0x8000184d5fa1c4dc72a2a49b0a30ea78a6c else 0))) else (if j < 277 then (if j < 276 then (if j = 274 then 0x8000197572969268ee79a35bc9b5197ea3a else 0) else (if j = 276 then 0x8000180d6ea1837d5280a35aea1ceb7a26f else 0)) else (if j < 291 then (if j = 277 then 0x8000195d82948c9ab263a49ad9ad0a7f253 else 0) else (if j < 384 then (if j = 291 then 0x80001a096a949b77e615a29c69492f8661b else 0) else (if j = 384 then 0x800016110c8cacb8964b49956ada2b8aa78 else 0))))) else (if j < 469 then (if j < 388 then (if j < 386 then (if j = 385 then 0x800016bd558f6698224b4e176a9e3185a61 else 0) else (if j = 386 then 0x80001565588e6759564b4bd5eab63a8826b else 0)) else (if j < 466 then (if j = 388 then 0x80001578ec92e98a563e46150afa2c8ae83 else 0) else (if j < 467 then (if j = 466 then 0x800015bd6297a697ae7a4b964ab64386265 else 0) else (if j = 467 then 0x800015a8fe96a6b9468345d58af23687e80 else 0)))) else (if j < 510 then (if j < 470 then (if j = 469 then 0x80001619629ee108b2614ad74ab24284e5f else 0) else (if j = 470 then 0x800015457693a1b8fe914b968aa64984666 else 0)) else (if j < 703 then (if j = 510 then 0x803ffc1cc3a590ab09d9af2325dab93d9eb else 0) else (if j < 705 then (if j = 703 then 0x803974ba5767d79e79c57857059de2ffd69 else 0) else (if j = 705 then 0x803aa8d9df42585d9df57f1775bdc9ffd5a else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 119 oHint uHint (119+k)) 656 8 := by
  decide +kernel


theorem checked : Rows 119 120 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row119

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
