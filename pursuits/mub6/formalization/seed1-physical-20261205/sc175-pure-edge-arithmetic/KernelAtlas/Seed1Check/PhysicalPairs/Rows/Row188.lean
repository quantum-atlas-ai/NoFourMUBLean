import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row188

private def oHint (j : Nat) : Nat := (if j < 359 then (if j < 354 then (if j < 352 then (if j < 351 then (if j = 350 then 0x526145b678647ff988228223e3c27db2d80 else 0) else (if j = 351 then 0x53de85b276613ff8c4627aa4f3d299add83 else 0)) else (if j < 353 then (if j = 352 then 0x5e1d66269d5ebff89c33726823fea5a4980 else 0) else (if j = 353 then 0x575c05d2875ebff7e88d76e6a3aab3a7981 else 0))) else (if j < 356 then (if j < 355 then (if j = 354 then 0x5e1b967e88563ff7c08d7267e402aca1589 else 0) else (if j = 355 then 0x6099b6e291587ff624ca76695386bd99591 else 0)) else (if j < 357 then (if j = 356 then 0x5ad9d6527e58bff738b96e67d3cac6a3188 else 0) else (if j < 358 then (if j = 357 then 0x5cd7e6ca8656fff499477ca9a2f2b9985a1 else 0) else (if j = 358 then 0x5d5966927c547ff5b1207da87362a89b997 else 0))))) else (if j < 444 then (if j < 374 then (if j < 372 then (if j = 359 then 0x619856a295507ff6e8c66d2983cad29d57d else 0) else (if j = 372 then 0x5c17a60e88577ff774b862a8b3eaeba5573 else 0)) else (if j < 375 then (if j = 374 then 0x5c17a63e82537ff5cd2e76a87356c49f98a else 0) else (if j < 443 then (if j = 375 then 0x5916b6327c547ff5f5296b28a366dba2d8d else 0) else (if j = 443 then 0xc6556ffe3269e765545296db2763a0778a2 else 0)))) else (if j < 447 then (if j < 445 then (if j = 444 then 0xc3542ffe616ae764ac479d1d669383740c4 else 0) else (if j = 445 then 0xc4d51ffe4d692584b87e9ddc47137f78ca3 else 0)) else (if j < 452 then (if j = 447 then 0xc6d64ffe476767854849989c97338a73cb5 else 0) else (if j < 453 then (if j = 452 then 0x635566968b51fff750b356eb443f019ed68 else 0) else (if j = 453 then 0x6a94165aa2563ff7409f542d34531599d4e else 0))))))

private def uHint (j : Nat) : Nat := (if j < 636 then (if j < 416 then (if j < 325 then (if j < 320 then (if j < 316 then (if j = 265 then 0x8000170303702088b94572669a35d598d0d else 0) else (if j < 317 then (if j = 316 then 0x8000169e2b8ab435fd3a4a62ca727194d50 else 0) else (if j = 317 then 0x800016c2318bf2d4d98548a1daba6195d61 else 0))) else (if j < 322 then (if j < 321 then (if j = 320 then 0x8000168a23902fe499d14761cae2599416c else 0) else (if j = 321 then 0x8000168e1390afb4ddcf47211ade6492d74 else 0)) else (if j < 324 then (if j = 322 then 0x800016921a92ed13d62a46603b2e4a93d87 else 0) else (if j = 324 then 0x800016a21b926ac3fe45439f5b624299187 else 0)))) else (if j < 369 then (if j < 327 then (if j < 326 then (if j = 325 then 0x800016aa169468240e66425f4b62419599b else 0) else (if j = 326 then 0x800016661b95e903fa623e9f9b8246931a3 else 0)) else (if j < 337 then (if j = 327 then 0x8000165217966583caaf3e9e9bc62996daf else 0) else (if j = 337 then 0x8000182daa90b105ed783796cc2ab381df9 else 0))) else (if j < 371 then (if j < 370 then (if j = 369 then 0x8000168d338ba139aa803b1528aa66aaa8b else 0) else (if j = 370 then 0x800016a1028e639986853e53d8a666a9a97 else 0)) else (if j < 397 then (if j = 371 then 0x800016291190e4298e7f3ed2c8da70aae8a else 0) else (if j = 397 then 0x803c28c5b341973ffda451528a5600e117c else 0))))) else (if j < 562 then (if j < 490 then (if j < 417 then (if j = 416 then 0x800016461a9a63c3cebc3adefbe62a95db4 else 0) else (if j < 487 then (if j = 417 then 0x80001636209edeb3af03371d7c56189adbe else 0) else (if j = 487 then 0x8000162613ddd3275de855d87df5b17c203 else 0))) else (if j < 496 then (if j < 495 then (if j = 490 then 0x80001641f7d09597d1ed571a5d0db780602 else 0) else (if j = 495 then 0x800015ea0ccf56975e005859dd2db07ea0a else 0)) else (if j < 531 then (if j = 496 then 0x8000164df4d3955771fd5759dd2dbc7c20e else 0) else (if j = 531 then 0x8000149b907ba16934fe67dcf9dec79110e else 0)))) else (if j < 573 then (if j < 570 then (if j < 567 then (if j = 562 then 0x80001cc9a16cdfc5ba1260e12a268f685b6 else 0) else (if j = 567 then 0x80001ce1b87c1db58de36323a99e846ada9 else 0)) else (if j < 572 then (if j = 570 then 0x80001bc17c6d63563a205fe00a2a8f69dc5 else 0) else (if j = 572 then 0x80001c29966d61561e1362209a3687689bd else 0))) else (if j < 630 then (if j < 618 then (if j = 573 then 0x80001c79b9795f95d1d962a279f2866b5a4 else 0) else (if j = 618 then 0x803e7ae2c179217638f50071aa92d297d16 else 0)) else (if j < 631 then (if j = 630 then 0x801707d64c836231bb2800581cbab2ba5bb else 0) else (if j = 631 then 0x80094906385ba944ee5000641af2a8aa5b5 else 0)))))) else (if j < 741 then (if j < 643 then (if j < 639 then (if j < 637 then (if j = 636 then 0x800018351e8fe37a91b96246abb31d9f587 else 0) else (if j < 638 then (if j = 637 then 0x8000186cf098a1baf5bb60c45c133c9fd7b else 0) else (if j = 638 then 0x8000184d418ae47a7d9a6646abd700a0d87 else 0))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x800018352d8a650a95a864071bb30aa1985 else 0) else (if j = 640 then 0x8000187d0094a0cb31b75f43bc3730a4d7a else 0)) else (if j < 642 then (if j = 641 then 0x80001830de98a15b11db5b04ebe347a4179 else 0) else (if j = 642 then 0x80001834f395a00af1ef5a859bc33da2189 else 0)))) else (if j < 707 then (if j < 645 then (if j < 644 then (if j = 643 then 0x8000185cb39f5ebb69f55b037c0b5ca2978 else 0) else (if j = 644 then 0x80001854ca9cdd6b3e095683ec0b58a3184 else 0)) else (if j < 667 then (if j = 645 then 0x80001865298ce29a95bc6bc78b73029a592 else 0) else (if j = 667 then 0x803ffcf6843d2ac5354dc2c1dcd2507098f else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x800017c1199620cab5e45c467b8b35a218b else 0) else (if j = 708 then 0x800017ccdfa19a6b7a235e44fb7351a058d else 0)) else (if j < 710 then (if j = 709 then 0x80001784df9e5dab262653857b8b5da6586 else 0) else (if j = 710 then 0x8000184116971d8ab1f78f4be966e3825bf else 0))))) else (if j < 756 then (if j < 744 then (if j < 742 then (if j = 741 then 0x803f57e193b67862ed5b0050fe478e9657c else 0) else (if j < 743 then (if j = 742 then 0x803ec80576b3b7c2f9800052ade39e94970 else 0) else (if j = 743 then 0x803e67e590b738b3a9270051ae538093189 else 0))) else (if j < 754 then (if j < 753 then (if j = 744 then 0x803e982d79b237f231a800531df7899716e else 0) else (if j = 753 then 0x803ff745cbb878b4d4c5070fce3f928e194 else 0)) else (if j < 755 then (if j = 754 then 0x803ff65de5b87934c4e20c8e8e439d8e586 else 0) else (if j = 755 then 0x803fc725a3b93a0454fb00507e57b38ed7b else 0)))) else (if j < 760 then (if j < 758 then (if j < 757 then (if j = 756 then 0x803ff68dcdb939d40110098f7e27b28f172 else 0) else (if j = 757 then 0x803ff70dbbb9ba83e0fe00ceeebb9892d83 else 0)) else (if j < 759 then (if j = 758 then 0x803e67bd83b47932b57c00518e3f939656f else 0) else (if j = 759 then 0x803ff731a4ba7b231d2f07d14e37998d575 else 0))) else (if j < 773 then (if j < 761 then (if j = 760 then 0x803ff6c5e0b5b87578b50d8ffddba789d8d else 0) else (if j = 761 then 0x803ff6bde8b77995649d0b8ece5b8e8bd99 else 0)) else (if j < 774 then (if j = 773 then 0x800015ce46a1170b9d76735d88a5dbb498f else 0) else (if j = 774 then 0x8000156a25a7981bc57b77dfb83dd0b158b else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 188 oHint uHint (188+k)) 592 3 := by
  decide +kernel


theorem checked : Rows 188 189 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row188

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
