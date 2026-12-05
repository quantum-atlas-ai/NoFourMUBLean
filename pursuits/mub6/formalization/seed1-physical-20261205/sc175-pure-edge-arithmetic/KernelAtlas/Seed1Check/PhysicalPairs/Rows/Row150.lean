import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row150

private def oHint (j : Nat) : Nat := (if j < 743 then (if j < 375 then (if j < 192 then (if j < 190 then (if j = 189 then 0xa66e1abdae19519ffe34dc5c57f933a2d24 else 0) else (if j < 191 then (if j = 190 then 0xa96fab65a5280d0ffe21e31bb7c534ac8f9 else 0) else (if j = 191 then 0xa22fda597920d32ffe4cdb5de7c123aa910 else 0))) else (if j < 193 then (if j = 192 then 0xa5ae7ac1a82290affe23dedd57f12ea4d0b else 0) else (if j < 194 then (if j = 193 then 0xa5f11ac5882a0f4ffe3be25db7c125aece5 else 0) else (if j = 194 then 0xa130bb59b9194faffe23e19c87a112af513 else 0)))) else (if j < 454 then (if j < 449 then (if j = 375 then 0x2351476ff40a2957399d37ab624283ffd47 else 0) else (if j < 450 then (if j = 449 then 0x2f8f26ffff13253771bb3c273212a8f897c else 0) else (if j = 450 then 0x2890770fd60e62e829ed3ce8926671ffd68 else 0))) else (if j < 741 then (if j < 455 then (if j = 454 then 0x2bcd26abff1125c735e039e8e1d2a5f6585 else 0) else (if j = 455 then 0x334c2663ff12239825d33d2601e2aaf8996 else 0)) else (if j < 742 then (if j = 741 then 0xf5216321dbfffbe6102684806effce2adce else 0) else (if j = 742 then 0xf12173e9b0fff98650348a00be0bcc2cde8 else 0))))) else (if j < 756 then (if j < 753 then (if j < 744 then (if j = 743 then 0xede3e3ba00ef3be6840180817edba82c9f3 else 0) else (if j < 752 then (if j = 744 then 0xeee2a431b0fff8f59c568282ee3fc93b19d else 0) else (if j = 752 then 0xe961133e05f0792790018e004de39a29a2a else 0))) else (if j < 754 then (if j = 753 then 0xd861540e2fd676c8440189447d234f35e40 else 0) else (if j < 755 then (if j = 754 then 0xe06132ba40e33708800195802d7f562f255 else 0) else (if j = 755 then 0xe5e2439a09e638a7981492001db37429251 else 0)))) else (if j < 759 then (if j < 757 then (if j = 756 then 0xdc21539e1fe6746880069a801cb35138e50 else 0) else (if j < 758 then (if j = 757 then 0xeb2372c22aebba96fc1a8bc01ecb7b29e1b else 0) else (if j = 758 then 0xf462b335c9fe3a65986f8bc01ef3b02c9cf else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0xeae47371fff0b8a6b8358dc01e338f30a07 else 0) else (if j = 760 then 0xcda0849239cab2d950019244fbe7243ea6a else 0)) else (if j < 762 then (if j = 761 then 0xcf6234524dcaf468d4018d852c9f1a4024f else 0) else (if j = 762 then 0xd0a1541a55c6f2d9980196429c4b123de7a else 0))))))

private def uHint (j : Nat) : Nat := (if j < 601 then (if j < 397 then (if j < 273 then (if j < 238 then (if j < 156 then (if j < 155 then (if j = 154 then 0x80001ab597a8589755cab4d6da358c705f9 else 0) else (if j = 155 then 0x80001b096fab1a66fdcbb4964a758a70df6 else 0)) else (if j < 164 then (if j = 156 then 0x80001b6956a5d8a6522ab4569a4986751f0 else 0) else (if j = 164 then 0x80001b4162aa1a6689ecb456ea4d87765e3 else 0))) else (if j < 265 then (if j < 251 then (if j = 238 then 0x803ff6ba50d5e3012e30786372b5e0d9df5 else 0) else (if j = 251 then 0x803ff1eb8abe9b36b1a89f0d4cad664def2 else 0)) else (if j < 270 then (if j = 265 then 0x803ff625d9d6e3c2ee4b829fb2d9c8cae51 else 0) else (if j < 272 then (if j = 270 then 0x803f5ffd85479da8bd56a4d1e889e6a71a1 else 0) else (if j = 272 then 0x800017ba66a9c75a71ee945ff9be555a18d else 0))))) else (if j < 280 then (if j < 276 then (if j < 274 then (if j = 273 then 0x8003770e78aa801c5201901f59a65b5b9a2 else 0) else (if j = 274 then 0x80001962679a94c6c1d69ae2c92e3959185 else 0)) else (if j < 277 then (if j = 276 then 0x800017b265aa46caa5eb94dfc9ca585559b else 0) else (if j = 277 then 0x80001946779b10f7b9c99a22a9564356d81 else 0))) else (if j < 285 then (if j < 283 then (if j = 280 then 0x80001912689d549779b29922696e4253592 else 0) else (if j = 283 then 0x800019fe70941bd57da19ea4a8e63054985 else 0)) else (if j < 307 then (if j = 285 then 0x80001a726b9865a39958a2e5985a255458f else 0) else (if j < 308 then (if j = 307 then 0x8007a461d3a80c3ffdb18552e942454cf03 else 0) else (if j = 308 then 0x800016f665aa84bb7606921f99ba5e545aa else 0)))))) else (if j < 437 then (if j < 429 then (if j < 425 then (if j < 420 then (if j = 397 then 0x803ffc09b66d5d25a658d1dd27f1ed5d192 else 0) else (if j = 420 then 0x803ff96d6d824ec89331a25a549cd6a872e else 0)) else (if j < 428 then (if j = 425 then 0x800019235d5b2994f528abd0882a662d338 else 0) else (if j = 428 then 0x800018b72c6d29e33593a98e18b66b2c743 else 0))) else (if j < 433 then (if j < 432 then (if j = 429 then 0x80001877075d6945b573a691784e6131728 else 0) else (if j = 432 then 0x8000192ace67e5e65961a6d268025a39711 else 0)) else (if j < 434 then (if j = 433 then 0x800018c6d15f27f57db0a4115872643431b else 0) else (if j < 436 then (if j = 434 then 0x8000195ecd65e6c54593a710c8466935f18 else 0) else (if j = 436 then 0x800018c6c779e75405b5a6cea89e6c3232f else 0))))) else (if j < 527 then (if j < 523 then (if j < 520 then (if j = 437 then 0x800018bead74e575bd95a591184e5c3831a else 0) else (if j = 520 then 0x8000138e8aa36829b9145a9faa6a5f86193 else 0)) else (if j < 524 then (if j = 523 then 0x800014ee3aa127d8fd47621e6a2257855a5 else 0) else (if j = 524 then 0x8000150e22aa2928c927615e5a7a4a8619e else 0))) else (if j < 529 then (if j < 528 then (if j = 527 then 0x800016a5b7aaa6c8d54e66dcca4a3d8c19f else 0) else (if j = 528 then 0x80001721d49f65d831796b9d1a0235875b4 else 0)) else (if j < 530 then (if j = 529 then 0x8000166dd8ab28d84939665cea3e4688da7 else 0) else (if j < 599 then (if j = 530 then 0x80001611d3a8e7e8496e69dcca324d851a7 else 0) else (if j = 599 then 0x800018e978a4a2582986705c5a32118adb4 else 0))))))) else (if j < 722 then (if j < 666 then (if j < 606 then (if j < 603 then (if j < 602 then (if j = 601 then 0x800018ad79a524f7c97f70dbda0e218a9b5 else 0) else (if j = 602 then 0x800018b59f9ea27799a773dcca1613859b9 else 0)) else (if j < 605 then (if j = 603 then 0x8000185d79a22427e5a5731bfa022a879af else 0) else (if j = 605 then 0x800017d59da86737497e709c0a2631859b4 else 0))) else (if j < 634 then (if j < 618 then (if j = 606 then 0x8000198945ac23d78181745b7a5a0e8a5ae else 0) else (if j = 618 then 0x803ff5925a8ce54376e174d8297a921636c else 0)) else (if j < 662 then (if j = 634 then 0x803ffded2ba31435ca1c4da0995144c0232 else 0) else (if j < 663 then (if j = 662 then 0x8000184a55a814059652726129d55d7ae68 else 0) else (if j = 663 then 0x8000178e4caa5405c6766d60d9ed6b7b66a else 0))))) else (if j < 691 then (if j < 669 then (if j < 667 then (if j = 666 then 0x8000184e6ba6d3c57a4b722239b9587926b else 0) else (if j = 667 then 0x8000189e809a1805162a78a379554c78266 else 0)) else (if j < 689 then (if j = 669 then 0x8000179256a956052e746fa0f9dd5b7c66f else 0) else (if j = 689 then 0x803ffe98f39596f5ea2b4b2309055cb6e34 else 0))) else (if j < 710 then (if j < 697 then (if j = 691 then 0x803ffded1da1134562594fa218e54cbf228 else 0) else (if j = 697 then 0x803fff449d94d4962e6c4625b8e561c39ed else 0)) else (if j < 720 then (if j = 710 then 0x803ff6c9ded19e8639bc89d2cce5995329b else 0) else (if j < 721 then (if j = 720 then 0x803c72c858fff376de07721b8bb36a40d24 else 0) else (if j = 721 then 0x803da3ec23fff366b2016e9acb67904092e else 0)))))) else (if j < 734 then (if j < 727 then (if j < 725 then (if j < 724 then (if j = 722 then 0x803c828488fff2969a08721a1b83804312a else 0) else (if j = 724 then 0x803da150a0fff42731fb75db2bfb5e3c923 else 0)) else (if j < 726 then (if j = 725 then 0x803de098d5fff2f7bde67699eb7f6f3cd41 else 0) else (if j = 726 then 0x803d4004edfef3e80dd4775a0bcf603a93f else 0))) else (if j < 729 then (if j < 728 then (if j = 727 then 0x803ff080e7fcf457a5d77497fb67a539d47 else 0) else (if j = 728 then 0x803db1c4c0fff1f795cb7319bba3813b140 else 0)) else (if j < 732 then (if j = 729 then 0x803e201507fff327fdc375d8cbcf8238542 else 0) else (if j < 733 then (if j = 732 then 0x803cd00539f6b1e775ef78996ba75d41536 else 0) else (if j = 733 then 0x803c500564ef716785e578183b4f7042d4b else 0))))) else (if j < 740 then (if j < 737 then (if j < 735 then (if j = 734 then 0x80398005afddaf7849cf7b193ad33748d70 else 0) else (if j = 735 then 0x803bd005c4e3aef83dae7a181b375643563 else 0)) else (if j < 738 then (if j = 737 then 0x803b800597e86fc895a57a994b6f4040163 else 0) else (if j < 739 then (if j = 738 then 0x80386005f9d06e48b5b37c18eabf254a182 else 0) else (if j = 739 then 0x803d5005a1e730e8c1837857eb13703cd76 else 0)))) else (if j < 764 then (if j < 763 then (if j = 740 then 0x8039c0065dbbeee8a59d7b17aa473f4ed8c else 0) else (if j = 763 then 0x80001cd9d122e816aa3da6d6966e6666e70 else 0)) else (if j < 765 then (if j = 764 then 0x80024df60d0068b67247a596c6825f6966c else 0) else (if j < 769 then (if j = 765 then 0x80046e72080069265e2ba0d656c6606ee5c else 0) else (if j = 769 then 0x80001c39bb2c66d69a6da7d8362a5d61e80 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 150 oHint uHint (150+k)) 624 9 := by
  decide +kernel


theorem checked : Rows 150 151 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row150

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
