import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row346

private def oHint (j : Nat) : Nat := (if j < 559 then (if j < 537 then (if j < 525 then (if j < 522 then (if j < 521 then (if j = 520 then 0x6130678411a6f6b9d1759ae719b9b3bc001 else 0) else (if j = 521 then 0x61ad681401a9730999a397668991cbaf040 else 0)) else (if j < 523 then (if j = 522 then 0x69edc964019cefa989bb9ce7d9159fb2456 else 0) else (if j < 524 then (if j = 523 then 0x66aed8f4019a722961c1a1677919a4b742e else 0) else (if j = 524 then 0x6a6eb91c01967049f1c0aa2818c180b5045 else 0)))) else (if j < 528 then (if j < 526 then (if j = 525 then 0x6d2d0a580192ad7921e5a12798dd8eb206a else 0) else (if j = 526 then 0x6fadbacc018a6b2961fcaba8586973b1c6f else 0)) else (if j < 529 then (if j = 528 then 0x6d2cea84018dec5921ffa4e7a8a191b046f else 0) else (if j < 530 then (if j = 529 then 0x6c6d49b40191ed09d5e9aae7e87187aec6d else 0) else (if j = 530 then 0x6bac49cc01912ce995f9a927388591ac878 else 0))))) else (if j < 542 then (if j < 539 then (if j < 538 then (if j = 537 then 0xcfe46ab9ec3b8bd6ebff6bbc02ec9ec820a else 0) else (if j = 538 then 0xd8221b65e52b4d96efff74b8a2ac76db205 else 0)) else (if j < 540 then (if j = 539 then 0xd9635bc196408be6ebff7af902147ed9e0a else 0) else (if j < 541 then (if j = 540 then 0xd9a42b99da370c368fff6b7ab24090d6e1c else 0) else (if j = 541 then 0xdce23c1983350bd78fff8376221065e71fa else 0)))) else (if j < 556 then (if j < 554 then (if j = 542 then 0xe2a2cbfdc92acdf6bfff78f692205bebe10 else 0) else (if j < 555 then (if j = 554 then 0xd06609c6182f0f072bff667c43588ecae02 else 0) else (if j = 555 then 0xd1a779f602368e6707ff613cd30ca0cba0d else 0))) else (if j < 557 then (if j = 556 then 0xdd62eb31e7218ee75fff78f622d85ae99f2 else 0) else (if j < 558 then (if j = 557 then 0xdba49b79e2284ce747ff6af9426881e0214 else 0) else (if j = 558 then 0xe025cb85cd2e8dd6f7ff6c38a23078e5e17 else 0)))))) else (if j < 674 then (if j < 604 then (if j < 561 then (if j < 560 then (if j = 559 then 0xe2e4ebadc1224e379bff7475d2405ef2608 else 0) else (if j = 560 then 0xd46759aa1325d06797ff66fa43707fd79f6 else 0)) else (if j < 600 then (if j = 561 then 0xd5a5da99bb38cd17abff73f972c481d8df4 else 0) else (if j < 602 then (if j = 600 then 0x706c3ac0018ca9d9a9fcaaa7b85d7aac491 else 0) else (if j = 602 then 0x6f6c3bb40185a8d8fe17a8e7987d81ad888 else 0)))) else (if j < 607 then (if j < 605 then (if j = 604 then 0x71ab5c600183e4293e30a967684980a90ab else 0) else (if j < 606 then (if j = 605 then 0x6eacaac401846989c218b3e7d81971ab087 else 0) else (if j = 606 then 0x70eb5b5401866669d21eaea7781979a70ad else 0))) else (if j < 672 then (if j = 607 then 0x706bdbf0017ca5c9a634b227681976a809f else 0) else (if j < 673 then (if j = 672 then 0x8d3216ce885f4a782783ffd72870795d691 else 0) else (if j = 673 then 0x8f71a78aad470e480f5fffd5c8048862e9b else 0))))) else (if j < 680 then (if j < 676 then (if j < 675 then (if j = 674 then 0x8cf2166e8e610ab8677bffd54860846029c else 0) else (if j = 675 then 0x8ef106ba865accd83b75ffd5d818876229a else 0)) else (if j < 677 then (if j = 676 then 0x8af255de7a7348a89f7affd5b87c845b6a3 else 0) else (if j < 679 then (if j = 677 then 0x8a32f6828266ca787f69ffd4c85c8b5beaf else 0) else (if j = 679 then 0x8cf1d6ca825d4cd86360ffd538108e5eeab else 0)))) else (if j < 685 then (if j < 682 then (if j = 680 then 0x8932f74e356d4bd84b62ffd368209c5aac7 else 0) else (if j < 683 then (if j = 682 then 0x8df1359a776f0b58cb6bffd428089461aae else 0) else (if j = 683 then 0x8af2456a697a4978fb69ffd30834995eabd else 0))) else (if j < 687 then (if j = 685 then 0x8af215f2407b4b28c361ffd368149c5cec2 else 0) else (if j < 715 then (if j = 687 then 0x8eb1349263828a395b5effd227cca5636c5 else 0) else (if j = 715 then 0x8a7235e1df94ca58e765ffd037d4b75dee5 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 662 then (if j < 536 then (if j < 470 then (if j < 466 then (if j = 421 then 0x803ff79a2865d97dcd54c89d453a2145285 else 0) else (if j = 466 then 0x803ff8b92a6cb414469d67f219a4cf829f7 else 0)) else (if j < 471 then (if j = 470 then 0x803ff7f541672f25e6b86431d9c8e87ddfe else 0) else (if j < 475 then (if j = 471 then 0x803ff7dd78736d951ea06eb1597cd77e200 else 0) else (if j = 475 then 0x803ff7455f6dad658ae173324948cd76615 else 0)))) else (if j < 593 then (if j < 587 then (if j = 536 then 0x800016e24c905ec9d15c725a366e98ae1a4 else 0) else (if j < 592 then (if j = 587 then 0x802f950638be239d58017c157c1237609fa else 0) else (if j = 592 then 0x803ff5a1c3e7aa16f0da784dcf9a664d9c6 else 0))) else (if j < 638 then (if j = 593 then 0x803365e222c0ec4a80017493acce5b5d9f1 else 0) else (if j < 660 then (if j = 638 then 0x803936f7de5e6be5b8c9453ff9758565174 else 0) else (if j = 660 then 0x800014edbf7821b92ec356ec99c98c91198 else 0))))) else (if j < 704 then (if j < 666 then (if j < 664 then (if j = 662 then 0x800016216e8dda8916e9566c69c57d91dab else 0) else (if j < 665 then (if j = 664 then 0x800015e189829e18fad856ec79b584919a5 else 0) else (if j = 665 then 0x80001629ae911d58c28059ab79d5938e1a2 else 0))) else (if j < 668 then (if j = 666 then 0x80001585ca8f18e8ded754ec39e5928eda2 else 0) else (if j < 701 then (if j = 668 then 0x80001449df8da058c2a654ec8a1da08d188 else 0) else (if j = 701 then 0x80045db401b2e634664cb99617ae1064227 else 0)))) else (if j < 740 then (if j < 706 then (if j = 704 then 0x8005fe4c01b0e504364dbd17b7d9f264a0f else 0) else (if j < 739 then (if j = 706 then 0x800cee6c01a963f4865eb11917bdf76a217 else 0) else (if j = 739 then 0x800016633a7064e7b53551ed58fa207cd91 else 0))) else (if j < 745 then (if j = 740 then 0x80001697ac566557194150b0b9121378576 else 0) else (if j < 746 then (if j = 745 then 0x800abeb801a12404ba5fb31947c5ef68e15 else 0) else (if j = 746 then 0x800dbffc038f64a45a5fb3dab7c5e16aa03 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 346 oHint uHint (346+k)) 432 5 := by
  decide +kernel


theorem checked : Rows 346 347 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment pass336 (append_segment pass352 pass368)) (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)))))

end Row346

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
