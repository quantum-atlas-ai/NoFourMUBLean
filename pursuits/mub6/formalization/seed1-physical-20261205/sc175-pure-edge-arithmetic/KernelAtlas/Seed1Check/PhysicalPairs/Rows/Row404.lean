import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row404

private def oHint (j : Nat) : Nat := (if j < 660 then (if j < 452 then (if j < 449 then (if j < 442 then (if j = 441 then 0x39d563b38c6a2605921e22aa649fff86585 else 0) else (if j = 442 then 0x37513217cc701f1859ea1aaad373ff9b994 else 0)) else (if j < 450 then (if j = 449 then 0x3bccd30bff5be3076dc60928c3efed9f1e5 else 0) else (if j < 451 then (if j = 450 then 0x37d1535bd363a2567609126b2437ff93d9e else 0) else (if j = 451 then 0x3bcf8277d968a2a779e215e8d3d3ff9a9b5 else 0)))) else (if j < 455 then (if j < 453 then (if j = 452 then 0x3a53942ba25e68451e12176a34fbff831ad else 0) else (if j < 454 then (if j = 453 then 0x3b8f7337bc602675f21714695473ff8c9c5 else 0) else (if j = 454 then 0x3acc82ffff5c5f7795f5086aa3bfdda35d1 else 0))) else (if j < 607 then (if j = 455 then 0x448c72dfff625fa85db10fa823e7c1abdd2 else 0) else (if j < 659 then (if j = 607 then 0x3398dffcae496f0176ec84bbf573d22ec1b else 0) else (if j = 659 then 0xf9e83ffdcd1411bf68e8fa8d4668f4fe4d0 else 0))))) else (if j < 666 then (if j < 663 then (if j < 661 then (if j = 660 then 0xf9a90fd5fc0053ffc0dafd0b2720c8f5110 else 0) else (if j < 662 then (if j = 661 then 0xfda94fd1b012912f5d22ffcba6fcc3facf1 else 0) else (if j = 662 then 0xf2679f39d91f0f1ef928ffcf562d27edcb5 else 0))) else (if j < 664 then (if j = 663 then 0xf4a71ffdad248f1e5d35f48e86b13ff4c99 else 0) else (if j < 665 then (if j = 664 then 0xf3281f2de511d0cf2d2bffce26a8efecce8 else 0) else (if j = 665 then 0xef69eeae0b1e118f80d3ffce66050eeacf5 else 0)))) else (if j < 669 then (if j < 667 then (if j = 666 then 0xf529afd9fa19ce3f2cf5ffcd068135ef8b1 else 0) else (if j < 668 then (if j = 667 then 0xeee9ff061612907f3506ffcd06d907e34fe else 0) else (if j = 668 then 0xfb2bbfc6001312affc93ff8a1698e6fad02 else 0))) else (if j < 670 then (if j = 669 then 0xfaa9dfd5a822ce5ea544ffcce6c90ff58b0 else 0) else (if j < 671 then (if j = 670 then 0xe76afe2da83a0c8da1b1ffcff67509e00eb else 0) else (if j = 671 then 0xf46aee09a028141e5164ffca573cc0ec133 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 520 then (if j < 470 then (if j < 467 then (if j < 440 then (if j = 418 then 0x800018a66b4d241d38af936595231b7bd05 else 0) else (if j < 466 then (if j = 440 then 0x800019c1fb60605a19868de1b4e691a514d else 0) else (if j = 466 then 0x800016c66c8a65479187802ae9127d5a51d else 0))) else (if j < 468 then (if j = 467 then 0x800016c63085e458cd957faaa8fe7e5b522 else 0) else (if j < 469 then (if j = 468 then 0x800016e2339365c8a547812ac94e775751f else 0) else (if j = 469 then 0x8000173e5a9361b8396681aa792a675bd2a else 0)))) else (if j < 473 then (if j < 471 then (if j = 470 then 0x800016127882e258c9a97d6c08de7f5d911 else 0) else (if j < 472 then (if j = 471 then 0x800015d29491e2d8ad607dacd912755c107 else 0) else (if j = 472 then 0x800016b63090a2c9ed42802bd91a715991b else 0))) else (if j < 475 then (if j < 474 then (if j = 473 then 0x800015365287a699b5757cec990a92580ff else 0) else (if j = 474 then 0x80001606689b63899d137f2ca94a6d5950a else 0)) else (if j < 476 then (if j = 475 then 0x80001492828c64a9bd787b6d890e865bcf2 else 0) else (if j = 476 then 0x8000160a538f62d8e98e7deb0936715e117 else 0))))) else (if j < 759 then (if j < 756 then (if j < 753 then (if j = 520 then 0x8000122fd496160bb505731b58c19499e5f else 0) else (if j < 754 then (if j = 753 then 0x8000184e808bd91715e89068f70e18541fd else 0) else (if j = 754 then 0x8000175eaa8c1617be008d6a1752035060a else 0))) else (if j < 757 then (if j = 756 then 0x800017f29c7c962772378e69f7060f50e0f else 0) else (if j < 758 then (if j = 757 then 0x8000189ea29114b6660d8f69a7021b4ea0a else 0) else (if j = 758 then 0x80001956678695959a6790e846b22352217 else 0)))) else (if j < 766 then (if j < 761 then (if j = 759 then 0x8000191a918354b6124c9068c6e2164fa1d else 0) else (if j < 762 then (if j = 761 then 0x80001836bb8d961759ca8f6a5716184f1fd else 0) else (if j = 762 then 0x8000178ac085539851fc8da997a9f64ca1a else 0))) else (if j < 781 then (if j < 767 then (if j = 766 then 0x800016d64f7a1cd9c5d487e656ce916918b else 0) else (if j = 767 then 0x800016da2e8622195d898a25e6ae9571d69 else 0)) else (if j < 782 then (if j = 781 then 0x800017861f885f0909ac8c2596fa896bd76 else 0) else (if j = 782 then 0x8000174df696e328ad7d8d65170e897215a else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 404 oHint uHint (404+k)) 368 11 := by
  decide +kernel


theorem checked : Rows 404 405 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row404

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
