import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row198

private def oHint (j : Nat) : Nat := (if j < 594 then (if j < 517 then (if j < 514 then (if j < 513 then (if j = 511 then 0xc91938d38528dfc63624612d733df6ffcf7 else 0) else (if j = 513 then 0xc55808cf742418a6ba9960aad319fbffd26 else 0)) else (if j < 515 then (if j = 514 then 0xc4d8187b8d289536a2c0636a22adfbffd40 else 0) else (if j < 516 then (if j = 515 then 0xc619c9077f1e1bf5e69963aa730df7ffd28 else 0) else (if j = 516 then 0xc85af96f6c182145e25662ebe3a1f1ffcf5 else 0)))) else (if j < 519 then (if j < 518 then (if j = 517 then 0xc71c09436c219d85ee73672ac379e7ffd0b else 0) else (if j = 518 then 0xcb5d19877c29214482536aad935ddbffce2 else 0)) else (if j < 585 then (if j = 519 then 0xc3d8f8939c1d19368e9f62e8f2ca02ffd4a else 0) else (if j < 589 then (if j = 585 then 0xc657a8276d329348de58602be34df3ffd0c else 0) else (if j = 589 then 0xc59818376b390de81ec664aae2d5ecffd2e else 0))))) else (if j < 778 then (if j < 598 then (if j < 596 then (if j = 594 then 0xc6d9e8bf692599376a6c62aae379f3ffd0b else 0) else (if j = 596 then 0xc79a88b3832e5836369165eb52edf0ffd1e else 0)) else (if j < 766 then (if j = 598 then 0xc499b8b7801e570706b164e8b315faffd38 else 0) else (if j < 767 then (if j = 766 then 0x67cd169fff3acfc90a3ab9e3d380e460fba else 0) else (if j = 767 then 0x728ac6dbff351209f9e1c963c368b66a78c else 0)))) else (if j < 780 then (if j < 779 then (if j = 778 then 0x6c4b26e7ff3ace692a35c3a3d380dd5bfac else 0) else (if j = 779 then 0x75cbe667ff3c90e9d1fec5239338cd6e386 else 0)) else (if j < 781 then (if j = 780 then 0x79c8e6cfff3b8f09d602d363e338c264379 else 0) else (if j < 782 then (if j = 781 then 0x6f8c3723ff4150685621bce25354f365fab else 0) else (if j = 782 then 0x7d8a570fff40918901eccce2130cdb6eb79 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 358 then (if j < 273 then (if j < 214 then (if j < 210 then (if j < 208 then (if j = 207 then 0x803ff496a7c01a0871786e2524e68066aa2 else 0) else (if j < 209 then (if j = 208 then 0x803ff516e3aa9d67717b65a564ee6f6eeb1 else 0) else (if j = 209 then 0x803ff492aed55498e5566f25d4b28063ea6 else 0))) else (if j < 212 then (if j < 211 then (if j = 210 then 0x803ff502e6be58b7e95a66a644ba706bab5 else 0) else (if j = 211 then 0x803ff4ca82c2d959bd3f6d26a4964b6b2c3 else 0)) else (if j < 213 then (if j = 212 then 0x803ff592e3a99d284d2b62a644ca516f2d3 else 0) else (if j = 213 then 0x803ff542cbd092f92d2868e774865e68ebf else 0)))) else (if j < 262 then (if j < 248 then (if j = 214 then 0x803ff66ab1b41668f541666754e255682c2 else 0) else (if j < 251 then (if j = 248 then 0x803ffd2506809a86d64b4171896969b453d else 0) else (if j = 251 then 0x803ffc498c7c97b6ea3645ea09514dbf9a0 else 0))) else (if j < 270 then (if j < 264 then (if j = 262 then 0x803e4ffc996f1d16563d436dd9cd61b5d59 else 0) else (if j = 264 then 0x803baffcb67c1a5426a44d2b595d77ad184 else 0)) else (if j < 272 then (if j = 270 then 0x80373ffd8b719d563152cfe378b19554563 else 0) else (if j = 272 then 0x803005f21a7f801eceae8de565d5549664b else 0))))) else (if j < 337 then (if j < 297 then (if j < 295 then (if j = 273 then 0x802c95da357fc01eb6a2892386658190a3f else 0) else (if j < 296 then (if j = 295 then 0x800015e199a16a566e305da698e9a3c0136 else 0) else (if j = 296 then 0x8000155de2a76c657a0b616728f191bed2f else 0))) else (if j < 308 then (if j < 304 then (if j = 297 then 0x800014e1efb56c7615bd5f28093581c111c else 0) else (if j = 304 then 0x80001586089e66d68a1462e738f594be928 else 0)) else (if j < 332 then (if j = 308 then 0x802ea53e267cc01ef2d48d2456256090e53 else 0) else (if j = 332 then 0x800015f9cb99e4177e365f6678e9a5bfd32 else 0)))) else (if j < 354 then (if j < 352 then (if j < 351 then (if j = 337 then 0x8000149601a96577dded6265f8e188c353b else 0) else (if j = 351 then 0x800e74a27492a19ff4016ca30875f3a4176 else 0)) else (if j < 353 then (if j = 352 then 0x8010543a6e9363cfe0016e2378a5f2a156d else 0) else (if j = 353 then 0x800af45a6893e6ff00016b23c8c1f6a6158 else 0))) else (if j < 356 then (if j < 355 then (if j = 354 then 0x800d74b66d9127fe7c016c2378a9f7a4167 else 0) else (if j = 355 then 0x8009a4b65a96aabdcc0169e47911f6a5944 else 0)) else (if j < 357 then (if j = 356 then 0x800504fa5d976a5d80016665090dfca8937 else 0) else (if j = 357 then 0x800014ba669caa4c803663e77991f5a84fd else 0)))))) else (if j < 663 then (if j < 442 then (if j < 373 then (if j < 359 then (if j = 358 then 0x8003c3ee7d92eb3e180167a6091defabd1e else 0) else (if j < 372 then (if j = 359 then 0x800053de599a2cede00162e4f92e00b3910 else 0) else (if j = 372 then 0x800015564598aa5b68856465a93e09a791e else 0))) else (if j < 397 then (if j < 374 then (if j = 373 then 0x80001586379d67ba70de64e6198208a3d11 else 0) else (if j = 374 then 0x800014526b952a8c44746666c94dfda9106 else 0)) else (if j < 441 then (if j = 397 then 0x80001446bc236b6a5a5e3deac4a27b9fe2c else 0) else (if j = 441 then 0x80001502429a2a6c246963a5b949ffac514 else 0)))) else (if j < 659 then (if j < 510 then (if j = 442 then 0x800014ea529fe51b04e5656749a1f8a54f9 else 0) else (if j < 652 then (if j = 510 then 0x803ff6913d8869288a3e4e254a6ed429e4b else 0) else (if j = 652 then 0x8000176d5a8f9bd61f4772dbc9164d52697 else 0))) else (if j < 661 then (if j < 660 then (if j = 659 then 0x800018d638732088d18c7aa57945b993161 else 0) else (if j = 660 then 0x800018ba7c642407f5877a262905a691581 else 0)) else (if j < 662 then (if j = 661 then 0x8000187a557121f7a9c07ca63919989197e else 0) else (if j = 662 then 0x80001956357a1d6851a480660969ad8cd5f else 0))))) else (if j < 719 then (if j < 666 then (if j < 664 then (if j = 663 then 0x800018d23d7a1c77fde17ee729499d8e563 else 0) else (if j < 665 then (if j = 664 then 0x80001932566ea057f5a17ee62931a48ed71 else 0) else (if j = 665 then 0x8000192e5b7ae0a879467d251979ba8c16c else 0))) else (if j < 668 then (if j < 667 then (if j = 666 then 0x8000191e73799cc7b5a87e6779619f8916d else 0) else (if j = 667 then 0x8000193a9471601719927fa6b92d968898e else 0)) else (if j < 669 then (if j = 668 then 0x8000186a7f7622c8096179a5793da98e988 else 0) else (if j = 669 then 0x8000188e597e5e16f5ee80674941858c17d else 0)))) else (if j < 765 then (if j < 763 then (if j < 762 then (if j = 719 then 0x8037f81c01dcadf5764554601aab736d8dc else 0) else (if j = 762 then 0x8000193deb97974a914daa5ddaadc36c94b else 0)) else (if j < 764 then (if j = 763 then 0x803ffa23cf0624983d39b69ea935516fdd7 else 0) else (if j = 764 then 0x8034cb33700062a81196a0dda8f1ac73de4 else 0))) else (if j < 773 then (if j < 772 then (if j = 765 then 0x802ffbb34d0064e7759a995e98c1bb769e3 else 0) else (if j = 772 then 0x803f48d7a70063696195bd1f6911616c1bc else 0)) else (if j < 777 then (if j = 773 then 0x803ff7ab55311e9a8d73c29f28795e6cdd8 else 0) else (if j = 777 then 0x803ffa73bf0ae368d911bedc28bd54739f0 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 198 oHint uHint (198+k)) 576 9 := by
  decide +kernel


theorem checked : Rows 198 199 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row198

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
