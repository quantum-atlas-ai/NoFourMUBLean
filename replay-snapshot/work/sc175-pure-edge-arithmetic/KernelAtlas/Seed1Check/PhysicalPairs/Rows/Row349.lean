import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row349

private def oHint (j : Nat) : Nat := (if j < 598 then (if j < 517 then (if j < 512 then (if j < 420 then (if j = 416 then 0x3b62d9fd5771d40ffd29c29558b447e35a5 else 0) else (if j < 421 then (if j = 420 then 0x29636ca0d974968e4137d813889001fb95b else 0) else (if j = 421 then 0x2a214ca4fb74921ead3fcf5238c00dffd69 else 0))) else (if j < 515 then (if j < 514 then (if j = 512 then 0x8fad437acb954e8a0a90416cfa180196f4f else 0) else (if j = 514 then 0x756b52de97a3e03b4d445a618b74375c7ff else 0)) else (if j < 516 then (if j = 515 then 0x796bd31eada39b7aed8454a38b401a64fff else 0) else (if j = 516 then 0x816c22c2cb9e170b01d551262abc01707f0 else 0)))) else (if j < 591 then (if j < 518 then (if j = 517 then 0x802c933ec3a4978b019a4ee5baec086bbff else 0) else (if j < 588 then (if j = 518 then 0x862d2332c69d142aae054a290a90017afbf else 0) else (if j = 588 then 0x96acb45ab78ccc28d70037f009c801bf6b8 else 0))) else (if j < 596 then (if j < 593 then (if j = 591 then 0x8aed1346d09d51caea0b48299a5401823b0 else 0) else (if j = 593 then 0x9b6d6492c68b8e477f1d34b1a97c01c4ea7 else 0)) else (if j < 597 then (if j = 596 then 0x7c2b132ea2a45b9bbd525ae2cad04f5b7ff else 0) else (if j = 597 then 0x7d2bf256bca09adb09b755251ad8016b3ff else 0))))) else (if j < 685 then (if j < 677 then (if j < 673 then (if j = 598 then 0x712b8256a1a4606aa58256e25bb80167ffa else 0) else (if j < 676 then (if j = 673 then 0x6e17fcfcf070e028b9e86d5fa97401a0b77 else 0) else (if j = 676 then 0x7356eab1a05b9e3a11e86562d8fc01c82e5 else 0))) else (if j < 681 then (if j < 679 then (if j = 677 then 0x71d71d7514615ed88a037060392c0197f97 else 0) else (if j = 679 then 0x71577d08ff61a0a91df16ce0294401a476f else 0)) else (if j < 682 then (if j = 681 then 0x72972e05065ca08845f86f203944019739b else 0) else (if j = 682 then 0x74570af5925c5f69e5dd6422c91001c6aec else 0)))) else (if j < 715 then (if j < 686 then (if j = 685 then 0x7696dc5d67501fc96df567a2790c01b5f28 else 0) else (if j < 687 then (if j = 686 then 0x7896dba1b150e07965d160a4591401c92d7 else 0) else (if j = 687 then 0x7a968a09ea525e5a41e15f2528d001d76a9 else 0))) else (if j < 718 then (if j < 717 then (if j = 715 then 0x7d165ba9eb3b5f29a5ec5e6608ec01ceeb8 else 0) else (if j = 717 then 0x7e56db061e3ee1998db855a7c90c01e924e else 0)) else (if j < 724 then (if j = 718 then 0x80569b525125e159c9c95229390c01f321e else 0) else (if j = 724 then 0x90e98b6a0130e3f6c68190df9577ff8cc2c else 0))))))

private def uHint (j : Nat) : Nat := (if j < 502 then (if j < 490 then (if j < 466 then (if j < 395 then (if j < 389 then (if j = 384 then 0x8003188e2c45f303be654a2cc62301df401 else 0) else (if j = 389 then 0x800fe89e1b6f6637b5b96ca5b7a545ffcc6 else 0)) else (if j < 397 then (if j = 395 then 0x800f58ce23772687499d6d26078148ffcc5 else 0) else (if j = 397 then 0x800de8e65c622d16e1627165d71d69ffcb2 else 0))) else (if j < 488 then (if j < 487 then (if j = 466 then 0x800058065853b022fe8146eda60ed9ea001 else 0) else (if j = 487 then 0x803666a3c9705714c62a483c079cd1ffc68 else 0)) else (if j < 489 then (if j = 488 then 0x80368703db601854be3048bb47c4cdffc6c else 0) else (if j = 489 then 0x80358813ae5898055217473ae7f4a6ffc94 else 0)))) else (if j < 495 then (if j < 492 then (if j < 491 then (if j = 490 then 0x80376653e76756759a1a473ce7c0bbffc6c else 0) else (if j = 491 then 0x803587a7b45b5c44960e49fab7d4b1ffc87 else 0)) else (if j < 493 then (if j = 492 then 0x8035183bbc5159648e3749b96810a9ffc98 else 0) else (if j = 493 then 0x8036275fdd5495f58e36487aa810acffc87 else 0))) else (if j < 497 then (if j < 496 then (if j = 495 then 0x8035e617d96c99f45e384bbaf7b0d1ffc67 else 0) else (if j = 496 then 0x80361617e8701494ce554a7ae7c4d5ffc65 else 0)) else (if j < 500 then (if j = 497 then 0x803576ffdd5999c48a3d4b79a7f0c9ffc75 else 0) else (if j < 501 then (if j = 500 then 0x80340713a5615ce46a294db8f7f0b7ffc89 else 0) else (if j = 501 then 0x8035966fd55fd89576294b3a77f8b7ffc79 else 0)))))) else (if j < 667 then (if j < 623 then (if j < 621 then (if j < 619 then (if j = 502 then 0x8033a763b25d1784fe4a4cb7f828b9ffc8e else 0) else (if j = 619 then 0x8006486e4d5f2c358a02556cc7190bffd0e else 0)) else (if j < 622 then (if j = 621 then 0x800578c2416a6ae599de586c571107ffd0e else 0) else (if j = 622 then 0x800a47d20f682a66fdff556ad78d0fffd0c else 0))) else (if j < 660 then (if j < 628 then (if j = 623 then 0x8009a7b2115e6e065a1d532b376111ffd18 else 0) else (if j = 628 then 0x800a27d9d2602e373e0d53ea77890effd1d else 0)) else (if j < 664 then (if j = 660 then 0x800d98ce40566ca8a1416da4f6baaae7801 else 0) else (if j < 665 then (if j = 664 then 0x800b89262561a9589d4d6e2536c285eec01 else 0) else (if j = 665 then 0x800b095a286c28a8a91c6d65b6aa6ff4801 else 0))))) else (if j < 762 then (if j < 757 then (if j < 668 then (if j = 667 then 0x800b59564d612a282d2b6fa5a69e85edc01 else 0) else (if j = 668 then 0x800ae8d63e61ebd8b51a6e65268aabe9001 else 0)) else (if j < 761 then (if j = 757 then 0x801386724686df8acd564de5c931b5ffc6a else 0) else (if j = 761 then 0x801536964e819fbb353e4e65b91db5ffc6e else 0))) else (if j < 780 then (if j < 767 then (if j = 762 then 0x801645ee727bde9c25334f65b90dbaffc6a else 0) else (if j = 767 then 0x800ed73dc27aa217ca76512369758dffc99 else 0)) else (if j < 781 then (if j = 780 then 0x800ec725a67f221712b44fa2b99188ffca7 else 0) else (if j < 782 then (if j = 781 then 0x800ea7d1a47cdfb7da8651e359898affc95 else 0) else (if j = 782 then 0x800c67cd978721173a7d5122d9b58fffc90 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 349 oHint uHint (349+k)) 432 2 := by
  decide +kernel


theorem checked : Rows 349 350 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment pass336 (append_segment pass352 pass368)) (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)))))

end Row349

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
