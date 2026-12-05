import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row180

private def oHint (j : Nat) : Nat := (if j < 679 then (if j < 447 then (if j < 428 then (if j < 424 then (if j = 423 then 0xbf1118efff5f2c920cf96f68b6ef833998c else 0) else (if j < 425 then (if j = 424 then 0xbe914877ff5eacb1dd236ee9c6af973957b else 0) else (if j = 425 then 0xc05318c7ff59eb82b0ff6966878b903719f else 0))) else (if j < 444 then (if j < 443 then (if j = 428 then 0xc35238bfff5caee1511a6d2b668f8e3f562 else 0) else (if j = 443 then 0xc5d9affdfb62a715f8807f98593f9a8049a else 0)) else (if j < 445 then (if j = 444 then 0xc2d92ffe1764a6d59076811968f37a7f8b7 else 0) else (if j = 445 then 0xc4599ffe0e62a5357ca88399092b7982c9a else 0)))) else (if j < 675 then (if j < 673 then (if j < 672 then (if j = 447 then 0xc59abffe115ee6e610757e58e957847f4a9 else 0) else (if j = 672 then 0x5373cffced3f1b2c3d61e3d6e3b1a3cc93d else 0)) else (if j < 674 then (if j = 673 then 0x4df38ffcba491a4c9965ffd6e2898bbf163 else 0) else (if j = 674 then 0x4b34cffcff41d99c9d45f6967291a7c914b else 0))) else (if j < 677 then (if j < 676 then (if j = 675 then 0x4c329ffcd047db3c3d5aea58330d82ca162 else 0) else (if j = 676 then 0x50f34ffd08361bcc395fe099732dbbcd128 else 0)) else (if j < 678 then (if j = 677 then 0x5072dffcf3389b5c5d6cf6193279babd940 else 0) else (if j = 678 then 0x54704ffc9f485d2bd187f41af2a99db216a else 0))))) else (if j < 687 then (if j < 683 then (if j < 681 then (if j < 680 then (if j = 679 then 0x5230dffcc43f5d1bf17ee89ad3059cbe156 else 0) else (if j = 680 then 0x55efcffce4349dbbb58eec5c82adc0b194f else 0)) else (if j < 682 then (if j = 681 then 0x49b1bffcd7411bac6160fc9aa1d99abb162 else 0) else (if j = 682 then 0x49721ffcef3e5bdc3d56e71ac29198cad4c else 0))) else (if j < 685 then (if j < 684 then (if j = 683 then 0x47b3affd0e35dafcc148f81a91b1b9c6534 else 0) else (if j = 684 then 0x5c2d1ffcbd3b603af9a2dd5e5355b7a996b else 0)) else (if j < 686 then (if j = 685 then 0x4ef09ffce8339d6c1d78e79cc289acbfd43 else 0) else (if j = 686 then 0x42313ffce13edc5c9d45f91d21458cc1d5f else 0)))) else (if j < 716 then (if j < 714 then (if j < 713 then (if j = 687 then 0x4472cffd08345c2cb940ea9d51a9adcf529 else 0) else (if j = 713 then 0x526e4ffcde385e9b7d84efde3239b0ab16b else 0)) else (if j < 715 then (if j = 714 then 0x5d6b6ffcd534621a999fd99f4365baa3d7b else 0) else (if j = 715 then 0x4bb0affcfc291d9c8570f1df0195bfbb930 else 0))) else (if j < 718 then (if j < 717 then (if j = 716 then 0x4e6e8ffcdc335ebbdd81e9de0249a8b7d59 else 0) else (if j = 717 then 0x472efffcd7379eac495bf49f916d92b6d65 else 0)) else (if j < 723 then (if j = 718 then 0x532d5ffcf626e01bb18de4202279b5ae95a else 0) else (if j = 723 then 0x4ced4ffce82be11c0962ee2171ad9fae565 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 404 then (if j < 326 then (if j < 241 then (if j < 214 then (if j < 194 then (if j < 193 then (if j = 190 then 0x803ff52b4f8513a9a9ace919a345c64d6ef else 0) else (if j = 193 then 0x803ff33f1b8bd7ea19dfef5a7321bc4fad4 else 0)) else (if j < 208 then (if j = 194 then 0x803ff4e7317598dacd80eb18b38daf512ee else 0) else (if j < 212 then (if j = 208 then 0x80001b26065462d5be45a9289405f957a7b else 0) else (if j = 212 then 0x80001bfdfa5a61d5d20dafa973bdee56274 else 0)))) else (if j < 223 then (if j < 217 then (if j = 214 then 0x80001cc9fa58deb5fa07b3eb4359de5327b else 0) else (if j < 222 then (if j = 217 then 0x800018720a48266ab1ac9463e5722e98d87 else 0) else (if j = 222 then 0x800018167335e9daad6b9f65f45a3a96d7b else 0))) else (if j < 226 then (if j = 223 then 0x800018da5d31e6aae1889d6514ce2b9b572 else 0) else (if j < 238 then (if j = 226 then 0x8000186ea53ea60a1561a3a54476289757d else 0) else (if j = 238 then 0x80001a4b1f7853b5f5b65eedab49449a92c else 0))))) else (if j < 320 then (if j < 316 then (if j < 314 then (if j = 241 then 0x800017f6a5579d98bdf46f6ada81609a931 else 0) else (if j = 314 then 0x800015ea898472c968614065abcdd19a57a else 0)) else (if j < 317 then (if j = 316 then 0x800016ae37883436711643a44bd9d79718a else 0) else (if j < 318 then (if j = 317 then 0x80001636399070461d6840259c01b998d90 else 0) else (if j = 318 then 0x8000153a708eeb6954f93d669bf9ad9c987 else 0)))) else (if j < 323 then (if j < 321 then (if j = 320 then 0x800016263e8aee0511e43f267bd9c097591 else 0) else (if j < 322 then (if j = 321 then 0x800016d2068cb05429fb40e4fbe5cb94d9f else 0) else (if j = 322 then 0x800016320896eb33de603c660c25ad975a4 else 0))) else (if j < 324 then (if j = 323 then 0x800016f6178d2a75a9e142650bb9bd971a6 else 0) else (if j < 325 then (if j = 324 then 0x800015921a9825c5965d3ce68c199d9a99f else 0) else (if j = 325 then 0x800016a22d9062a46ea33c66abd5ae97dac else 0)))))) else (if j < 362 then (if j < 342 then (if j < 328 then (if j < 327 then (if j = 326 then 0x800016b60c96a6a2eac338a63c1daf95db8 else 0) else (if j = 327 then 0x800015c5ef9f60b43b0737268c4d9099dba else 0)) else (if j < 331 then (if j = 328 then 0x8000164e1799dc3586c83a263c099a9a9b6 else 0) else (if j < 340 then (if j = 331 then 0x800016e9fb935ff48ada3b25fbd5a597dc4 else 0) else (if j = 340 then 0x803abb4b55394b5951d9eab160052470654 else 0)))) else (if j < 345 then (if j < 343 then (if j = 342 then 0x803e0adb0c0b522a6e42edb2a004e374a61 else 0) else (if j < 344 then (if j = 343 then 0x803c3a034a2d8cd9ae36f0b0a0050d73a50 else 0) else (if j = 344 then 0x803b7b92ed2d8cfa320de4334005157165b else 0))) else (if j < 346 then (if j = 345 then 0x803b3b1358354a6a01d5ee3130051e6de58 else 0) else (if j < 361 then (if j = 346 then 0x803d1b131e258aca0e47e9f270051172e4e else 0) else (if j = 361 then 0x800017a55b8e5c49526b665d36962b97e66 else 0))))) else (if j < 370 then (if j < 365 then (if j < 364 then (if j = 362 then 0x8000165548992279324c6f1c76223395a6b else 0) else (if j = 364 then 0x8000176d1598e1b86e78721d25da2f92e76 else 0)) else (if j < 367 then (if j = 365 then 0x8000167967902238a66f6f5bf64a3093a74 else 0) else (if j < 369 then (if j = 367 then 0x80001781408c2208b2636fdd26023494e68 else 0) else (if j = 369 then 0x800017490a8b61a9029f6adc56262c97a7d else 0)))) else (if j < 378 then (if j < 371 then (if j = 370 then 0x80001764a29b256856b1749cb5763193a89 else 0) else (if j < 377 then (if j = 371 then 0x800015d0d9a32788c67f761ba59a3593e84 else 0) else (if j = 377 then 0x800017151d932617d67e77dc558e3e90a7a else 0))) else (if j < 397 then (if j = 378 then 0x800015812b92a5992e876e1ad5ee4c95a7d else 0) else (if j < 403 then (if j = 397 then 0x8039b899c8365c3ffd79608c3c5990dd1a2 else 0) else (if j = 403 then 0x803e66f9b34169efa8f13d29980520ffd59 else 0))))))) else (if j < 539 then (if j < 501 then (if j < 417 then (if j < 410 then (if j < 409 then (if j = 404 then 0x803f2761c441e95fe8bc39ab07ad23ffd64 else 0) else (if j = 409 then 0x803d682d9343a41ffd07406a578534f9d65 else 0)) else (if j < 414 then (if j = 410 then 0x803cf865a845239ffce63f2b672d43f4d73 else 0) else (if j < 416 then (if j = 414 then 0x803d5795745ae31ffd034169878131fc168 else 0) else (if j = 416 then 0x800015ea129a1f03873b34a7dc199898dba else 0)))) else (if j < 497 then (if j < 419 then (if j = 417 then 0x800015962ba296a47b5f3227cc518a9c1b7 else 0) else (if j < 492 then (if j = 419 then 0x80001585eb9e5876272937e6ec058c9c5bc else 0) else (if j = 492 then 0x800016b63aba1676de177e5a0c71376aa67 else 0))) else (if j < 498 then (if j = 497 then 0x8000158655ba5906d21f811b4c292e6aa64 else 0) else (if j < 500 then (if j = 498 then 0x8000160dd6bbd828aa117e1a9c292a70665 else 0) else (if j = 500 then 0x800015120bbedbb7362f801a7c611f6da69 else 0))))) else (if j < 531 then (if j < 510 then (if j < 502 then (if j = 501 then 0x800014c20ac0d918422580dbabfd226e266 else 0) else (if j = 502 then 0x8000157607b717c7be577f5b8bcd2c6ca76 else 0)) else (if j < 526 then (if j = 510 then 0x803ff6895f62974b5b351b657b39807cf04 else 0) else (if j < 529 then (if j = 526 then 0x8000138f869d23a858d75778e712366ed5f else 0) else (if j = 529 then 0x8000137b599a65b85cf15a36973a3970566 else 0)))) else (if j < 534 then (if j < 532 then (if j = 531 then 0x80001403f4815f0930d0b45579524c6519a else 0) else (if j < 533 then (if j = 532 then 0x8000147b5787e2b87927af55b93a47681aa else 0) else (if j = 533 then 0x8000139f877ea0d97134aa96e95a496b594 else 0))) else (if j < 535 then (if j = 534 then 0x800014c3a67d5d692d19b1d5894a3f685a5 else 0) else (if j < 537 then (if j = 535 then 0x80001583a992dbf7d8fabd14092e35611bf else 0) else (if j = 537 then 0x80001ded1288dd854e26d10f292a295320d else 0)))))) else (if j < 744 then (if j < 670 then (if j < 546 then (if j < 541 then (if j = 539 then 0x80001d11048d61357e10c7d0b9322e54e09 else 0) else (if j = 541 then 0x80001becec85e3664e39b9d289222f57a1b else 0)) else (if j < 566 then (if j = 546 then 0x800015a36e86a108a0dcb1d5094a45655b3 else 0) else (if j < 600 then (if j = 566 then 0x80001a49857d631771e9736d77a638635b1 else 0) else (if j = 600 then 0x8000133b6ba222f8210c5a37574a2f6fd63 else 0)))) else (if j < 741 then (if j < 671 then (if j = 670 then 0x803bdcc26879a0b1f9f6ffcba891dd4be13 else 0) else (if j < 712 then (if j = 671 then 0x803eec16755b6c3231c8ffca3975c647617 else 0) else (if j = 712 then 0x800014f566c49dfb35a771a5e8e57aadd7a else 0))) else (if j < 742 then (if j = 741 then 0x803ff7f551c4bd91b95903d17fd7318f578 else 0) else (if j < 743 then (if j = 742 then 0x803ff82d12b2bcb23dbc08d29f47528956e else 0) else (if j = 743 then 0x803e987565c4fc52e8ec00529ff31f8e584 else 0))))) else (if j < 760 then (if j < 754 then (if j < 753 then (if j = 744 then 0x803ff8dd2bb8bd6015df02913fe33f8f96d else 0) else (if j = 753 then 0x803ff6e1c8c23d35744c06934f673589186 else 0)) else (if j < 756 then (if j = 754 then 0x803ff4f60abfbbb5b8960c124f733c89976 else 0) else (if j < 758 then (if j = 756 then 0x803ff571eab0fc14e4ff0ed24f2f5887567 else 0) else (if j = 758 then 0x803eb7dd4cbbfac1c5b005512fff308f56e else 0)))) else (if j < 771 then (if j < 768 then (if j = 760 then 0x803ff5d9f5adbc27484f10947ea3538217d else 0) else (if j < 770 then (if j = 768 then 0x8000162a0ea15afb35716d2409716eb1d85 else 0) else (if j = 770 then 0x80001679c8ad17db29a86de4c9456cb2181 else 0))) else (if j < 773 then (if j = 771 then 0x800014fdecabdbfb0daf6ee4b94174ae986 else 0) else (if j < 774 then (if j = 773 then 0x800015b2559d963bdd7b6ae4699957b7580 else 0) else (if j = 774 then 0x8000148618b2986c2d796b6599695ab6d77 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 180 oHint uHint (180+k)) 592 11 := by
  decide +kernel


theorem checked : Rows 180 181 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row180

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
