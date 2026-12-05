import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row244

private def oHint (j : Nat) : Nat := (if j < 696 then (if j < 607 then (if j < 603 then (if j < 601 then (if j < 599 then (if j = 528 then 0x452c6ffcca888c14374060a0e890d683772 else 0) else (if j = 599 then 0x48eceffcd99187f4b330629f0930ec7ff59 else 0)) else (if j < 602 then (if j = 601 then 0x456b5ffcbb8ecdc4271f661ff8e8d184f54 else 0) else (if j = 602 then 0x46ab2ffd068cc8a44b275e1e7918f684f5a else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x432a9ffccb8ccbd49f1b655ed8fcd38176e else 0) else (if j = 604 then 0x48ab8ffd0e92c804570d67dc7988f78333d else 0)) else (if j < 606 then (if j = 605 then 0x41689ffcbd8b50d3ab17586298acd18df4b else 0) else (if j = 606 then 0x4468effcbd918dc43f0b58a16928e78bb32 else 0)))) else (if j < 692 then (if j < 689 then (if j < 688 then (if j = 607 then 0x3feacffcf0920d13bb03699ca968c186765 else 0) else (if j = 688 then 0x8807cf6ccb55d9bcad43ffcc24dda7c2957 else 0)) else (if j < 690 then (if j = 689 then 0x80874ffcd65219cc6136ee0ce509add2542 else 0) else (if j = 690 then 0x84490ffcda501b8bb546db52b4b1c2d0537 else 0))) else (if j < 694 then (if j < 693 then (if j = 692 then 0x8dc98ffcea475c0bc94be652243dd6ce126 else 0) else (if j = 693 then 0x8b89affcad4ddc5c2154f0d0b495bbc593a else 0)) else (if j < 695 then (if j = 694 then 0x9088effca0519bbc654aff90241db3be549 else 0) else (if j = 695 then 0x92496ffcc84c5c7c193ef9d1f375bec4948 else 0))))) else (if j < 704 then (if j < 700 then (if j < 698 then (if j < 697 then (if j = 696 then 0x90883ffcd24a9b0c3d4af3509475cdc5928 else 0) else (if j = 697 then 0x8f48bffcdb3e1c1c6958f08ff4e1d4ca10a else 0)) else (if j < 699 then (if j = 698 then 0x938a8ffc9d47dcbc4d6bf9d034ddcabad28 else 0) else (if j = 699 then 0x950c1ffcad459ddbc174e7d4d4a5d9bad24 else 0))) else (if j < 702 then (if j < 701 then (if j = 700 then 0x970bfffca14a5debe164fa126405cab8143 else 0) else (if j = 701 then 0x978cdffc804f1e1bcd72f4546465caaf545 else 0)) else (if j < 703 then (if j = 702 then 0x9bca3ffcd9431c3c2154fbd253c5dbbcd29 else 0) else (if j = 703 then 0x984c2ffcc740de3bb968eb15f3bdd4bed32 else 0)))) else (if j < 745 then (if j < 706 then (if j < 705 then (if j = 704 then 0x9b4c2fa4cb499dabe555ffd2f371c9b4955 else 0) else (if j = 705 then 0x9dcdeffcc33bdecb997ff0151429e5b4929 else 0)) else (if j < 730 then (if j = 706 then 0x9f0f9ffca7449fcb3d7ff3557429dea7d4d else 0) else (if j = 730 then 0xbad7ae525f007120dacfa25cd64a921930f else 0))) else (if j < 747 then (if j < 746 then (if j = 745 then 0xa08e3ffcd1381f4bad73f41603addab253a else 0) else (if j = 746 then 0xa54d8ff4e8315fcc2554ffd652f1ceb1942 else 0)) else (if j < 748 then (if j = 747 then 0xa1d1fffce62c614b0595e517c499eda5541 else 0) else (if j < 749 then (if j = 748 then 0xa54f9ffcfb2b614ba15eff94d38dd3a8d52 else 0) else (if j = 749 then 0xa98fcfd9281a617c2d5affd64375cfa8545 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 382 then (if j < 282 then (if j < 274 then (if j < 269 then (if j < 267 then (if j = 266 then 0x80001e1e3444a0d501e8bde574f5e047e74 else 0) else (if j < 268 then (if j = 267 then 0x80001e3a064522649a0fbfe4b4cde74727e else 0) else (if j = 268 then 0x80001e061a51a0e495eebde5e4ade14a675 else 0))) else (if j < 271 then (if j = 269 then 0x80001e021c3de1057602bc25f4d1e647a78 else 0) else (if j < 272 then (if j = 271 then 0x80001cadef4563d58a32b2248529fd4ce77 else 0) else (if j = 272 then 0x800018758b891b65332b401f4c522a67a34 else 0)))) else (if j < 277 then (if j < 275 then (if j = 274 then 0x800019818c7c69b28ae23ea01c1a4662a39 else 0) else (if j < 276 then (if j = 275 then 0x800018bda97be6144ac23e60fbfa3f6562c else 0) else (if j = 276 then 0x800018599b8b9e66ea7e411e2c96256a62a else 0))) else (if j < 279 then (if j < 278 then (if j = 277 then 0x800019819e79a7148686449fdbfa3e64a2b else 0) else (if j = 278 then 0x800019457872afa2b6c33ce0bc0a545ee39 else 0)) else (if j < 280 then (if j = 279 then 0x800019658385f4825e303adebc864d63e36 else 0) else (if j = 280 then 0x8000191da486ae9491f03edeac7a3b6822a else 0))))) else (if j < 310 then (if j < 290 then (if j < 283 then (if j = 282 then 0x800019b96c7cb35136b23a1f8c4a5b5f241 else 0) else (if j < 285 then (if j = 283 then 0x8000199dac74b102b65f3d20fbda5a62e2b else 0) else (if j = 285 then 0x800019c5698ffc214dd9391d8c8e6b62e35 else 0))) else (if j < 291 then (if j = 290 then 0x80001ec20748e19541c0c2260491df47e76 else 0) else (if j < 309 then (if j = 291 then 0x80001a095c7fb5a2fa0f429d4c7e5560a36 else 0) else (if j = 309 then 0x800018b9cc732ea4d61b3d21fbbe4b66620 else 0)))) else (if j < 359 then (if j < 312 then (if j = 310 then 0x800018e1d17b358485973a20fbfa566821c else 0) else (if j < 357 then (if j = 312 then 0x800019299c89b6c491693dde4c864768226 else 0) else (if j = 357 then 0x800015aa4e99217799e5176d6ba9d89a9a6 else 0))) else (if j < 374 then (if j < 372 then (if j = 359 then 0x800015b2228b6b279da8236b9b61e3991a2 else 0) else (if j = 372 then 0x80001642298dade5b1c320eacba9f3971a0 else 0)) else (if j < 380 then (if j = 374 then 0x80001556528daa76c9c71b2d5b8de899198 else 0) else (if j = 380 then 0x803a18ad6a45205ffd552cb065f9a9e418f else 0)))))) else (if j < 462 then (if j < 446 then (if j < 396 then (if j < 390 then (if j = 382 then 0x803a1859645b200ffd1b2a7105bda9e419e else 0) else (if j < 394 then (if j = 390 then 0x8039b8695f4420fffd69356cd689a0e318e else 0) else (if j = 394 then 0x8038b8c12153e00ffd61326f1621a6e0995 else 0))) else (if j < 444 then (if j = 396 then 0x803997dd71595e1ffd5232ae2615a6e4d96 else 0) else (if j < 445 then (if j = 444 then 0x800015066ace54175a0d6e15ee616d65a4f else 0) else (if j = 445 then 0x800015a66abd5506de356dd70db57967656 else 0)))) else (if j < 452 then (if j < 447 then (if j = 446 then 0x800015162ec354b81a366a975db5716b257 else 0) else (if j < 448 then (if j = 447 then 0x8000157264b996b77a166e981d657a69e4c else 0) else (if j = 448 then 0x8000144645dbd158521d6c963e616666653 else 0))) else (if j < 457 then (if j < 456 then (if j = 452 then 0x8000171df688e5b4e28a23ea0b75e5951c2 else 0) else (if j = 456 then 0x8000156e54ca10e7e22c6c172dd57667655 else 0)) else (if j < 460 then (if j = 457 then 0x8000148274d11356fa3c6f563e456963659 else 0) else (if j = 460 then 0x8036c3e61c681966dfff7a1218cd767138b else 0))))) else (if j < 509 then (if j < 504 then (if j < 463 then (if j = 462 then 0x803645322c58db65c7ff7651a92d7d71782 else 0) else (if j < 465 then (if j = 463 then 0x803634de1664d9363bff799138e58373380 else 0) else (if j = 465 then 0x8037c4ce1863d9664fff719348f57570794 else 0))) else (if j < 505 then (if j = 504 then 0x8000156e32acd78836416a99bcb97c6fa55 else 0) else (if j < 506 then (if j = 505 then 0x8000143e42bed7e7ba4f6d983d61696ae5b else 0) else (if j = 506 then 0x800014ea6db1d97696587098ad01736965b else 0)))) else (if j < 567 then (if j < 562 then (if j = 509 then 0x8038d51dfe5c189717ff6dd4c8c56f6c7ae else 0) else (if j < 563 then (if j = 562 then 0x80001c154a7b21761e26b50c7a565452234 else 0) else (if j = 563 then 0x80001a850984a597062ba2104a365c53e3a else 0))) else (if j < 572 then (if j < 570 then (if j = 567 then 0x80001c7d7982de7601f2bb0b8a8e4d52a24 else 0) else (if j = 570 then 0x80001a211f856706663a9d906a166757638 else 0)) else (if j < 573 then (if j = 572 then 0x80001ab13383a416523ea40f9a2a5656a3c else 0) else (if j = 573 then 0x80001bb1558a2255f5f3b10d7a7a5853623 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 244 oHint uHint (244+k)) 528 11 := by
  decide +kernel


theorem checked : Rows 244 245 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384))) (append_segment (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)) (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))))))

end Row244

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
