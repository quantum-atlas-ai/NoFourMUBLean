import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row251

private def oHint (j : Nat) : Nat := (if j < 604 then (if j < 304 then (if j < 300 then (if j < 294 then (if j = 293 then 0x710b760ee95dc1982bff16df1e3a9d82d85 else 0) else (if j < 299 then (if j = 294 then 0x6307762b6e52c0174bec06e12fb68e7e969 else 0) else (if j = 299 then 0x878d17e68b59ce84cbff55559c72b46b5dd else 0))) else (if j < 302 then (if j < 301 then (if j = 300 then 0x8f50b7e62761cf35afff5fd5bb12b06f1fa else 0) else (if j = 301 then 0x76884692f15b88b5d7ff291b9e4eb273d98 else 0)) else (if j < 303 then (if j = 302 then 0x7250268ebd6c8019779325616d3a5f8c57d else 0) else (if j = 303 then 0x620be6433c634018778b0fe50ee25689947 else 0)))) else (if j < 599 then (if j < 306 then (if j < 305 then (if j = 304 then 0x7bc537c331524ee2a7ff42554f5ebd5e1a2 else 0) else (if j = 305 then 0x92cde85e405fd4f37fff6a127b8ecd639f8 else 0)) else (if j < 335 then (if j = 306 then 0x9394184df06a4c764fff6a55ea869171e04 else 0) else (if j = 335 then 0x8c50e85a47618cf54fff6295dbca986d9de else 0))) else (if j < 602 then (if j < 601 then (if j = 599 then 0x4c794ffd85b6805336d0b019f7e103397c7 else 0) else (if j = 601 then 0x48355ffd49b10782fabdb39a27a0e446fae else 0)) else (if j < 603 then (if j = 602 then 0x47361ffd7fb241a336d1a6d947910e46bc9 else 0) else (if j = 603 then 0x43b3bffd51ab85939ac5a91a6794ed483c8 else 0))))) else (if j < 770 then (if j < 764 then (if j < 607 then (if j < 606 then (if j = 604 then 0x4038dffd9cbd0022c2bfa899d7e8f943fc5 else 0) else (if j = 606 then 0x41f39ffd53b14802bab8a41c97d0ee4bb9d else 0)) else (if j < 763 then (if j = 607 then 0x3b745ffd60b50722b2b0a8d9f7b0d44ffc4 else 0) else (if j = 763 then 0x5115b5cbff21533a36528624f720bd8d6e5 else 0))) else (if j < 768 then (if j < 765 then (if j = 764 then 0x57163617ff1a540a7e3b892197acd88a2dd else 0) else (if j = 765 then 0x5d95574ffd00567a822f8ca18808c690eaf else 0)) else (if j < 769 then (if j = 768 then 0x47d5b5bfff285139b27a76ea6648b68d30b else 0) else (if j = 769 then 0x4e14446bff33907b0a58916266a8b787f1a else 0)))) else (if j < 774 then (if j < 772 then (if j < 771 then (if j = 770 then 0x4855154bff32cf2a22737c281610c58832d else 0) else (if j = 771 then 0x4ad1a437ff2a0fbb52859428d5848589f1d else 0)) else (if j < 773 then (if j = 772 then 0x529405a3ff1412dac2728be726a4a58a6ee else 0) else (if j = 773 then 0x4616067bff1e50994697656d9640c888320 else 0))) else (if j < 776 then (if j < 775 then (if j = 774 then 0x4214a59bff2acf19a2a06eaee55caf89734 else 0) else (if j = 775 then 0x5091743bff25d13bbe629da49658838c2fe else 0)) else (if j < 777 then (if j = 776 then 0x4cd5160bff21911a126c78a746dcc888312 else 0) else (if j = 777 then 0x4c16274bff101409226e6928c7acc28e6f1 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 440 then (if j < 368 then (if j < 291 then (if j < 279 then (if j < 274 then (if j < 267 then (if j = 266 then 0x80001db220565da569e8c2290435ca49e65 else 0) else (if j = 267 then 0x80001d9a14565e554df7c168b415d34aa6b else 0)) else (if j < 278 then (if j = 274 then 0x800019a5c16cee11e2c86c7115fa6f3e659 else 0) else (if j = 278 then 0x800019e1af6a30e1beb26af1f5ca8039a5f else 0))) else (if j < 283 then (if j < 282 then (if j = 279 then 0x800019b1b7747471be58627315a2863e65e else 0) else (if j = 282 then 0x80001981b26fb151c6aa63b1e5e6863be66 else 0)) else (if j < 284 then (if j = 283 then 0x80001985c46e30a22291683275aa7f3f653 else 0) else (if j < 285 then (if j = 284 then 0x8000197dab7a76a22a1c5933b5ae963fa60 else 0) else (if j = 285 then 0x80001919a37d7422664a58f156129642663 else 0))))) else (if j < 363 then (if j < 361 then (if j < 360 then (if j = 291 then 0x80001975a373f2d29a606471b5e6873ea5a else 0) else (if j = 360 then 0x80381a970f5a8ea98198873ff21e1f5d5c7 else 0)) else (if j < 362 then (if j = 361 then 0x803aebb2ec554b09b1b78ffff1d218589ce else 0) else (if j = 362 then 0x8037aae2d65dd04955a48afff1e2125c5d7 else 0))) else (if j < 365 then (if j < 364 then (if j = 363 then 0x80349972e55ad49979b07bbff28a13631ce else 0) else (if j = 364 then 0x80390b0ec85e4ea921cc8dfff192125c9db else 0)) else (if j < 366 then (if j = 365 then 0x8038da56e553d10935db877ff2020a609d2 else 0) else (if j < 367 then (if j = 366 then 0x80397b56e24e0f19e5a88abff2420b5a5ce else 0) else (if j = 367 then 0x80395b6ac44ad1d98db887bff21a035d5df else 0)))))) else (if j < 380 then (if j < 373 then (if j < 370 then (if j < 369 then (if j = 368 then 0x80393a8ed14b90f9b1e587fff249ff5f5ce else 0) else (if j = 369 then 0x803b8b4ab543d029adfe8c3ff201f55e9da else 0)) else (if j < 371 then (if j = 370 then 0x803a7b0e8650914952108e3ff195f2605e9 else 0) else (if j = 371 then 0x8036ba42975c93a91de7873ff1ddff611e4 else 0))) else (if j < 376 then (if j < 375 then (if j = 373 then 0x8000165e27901eb486f938bb372dc574205 else 0) else (if j = 375 then 0x80001682348da2549aad37bc56d9e1735f6 else 0)) else (if j < 377 then (if j = 376 then 0x80396a9ed34855296dbb893ff215ed615df else 0) else (if j < 378 then (if j = 377 then 0x803aeae6c04893c911e88cbff1c1eb615e7 else 0) else (if j = 378 then 0x803ffa4ec73a53d9921fa6f9a251af675e4 else 0))))) else (if j < 387 then (if j < 384 then (if j < 382 then (if j = 380 then 0x803e88f94c4c60affd404db473a196d19b6 else 0) else (if j = 382 then 0x803e78a53c5a210ffd284b74f36d94d21c6 else 0)) else (if j < 385 then (if j = 384 then 0x803b364e8e7c10e6675320bff345f86232d else 0) else (if j < 386 then (if j = 385 then 0x803b46ce9a7a0e36575f1fbff34e046331e else 0) else (if j = 386 then 0x803b26268d7f0f171b4423bff32e076171b else 0)))) else (if j < 390 then (if j < 388 then (if j = 387 then 0x8039865e8e7f8ec70b3b257ff34e0d62b01 else 0) else (if j = 388 then 0x803bb6066b7f0e280343237ff356045b32e else 0)) else (if j < 394 then (if j = 390 then 0x803ff92d504c207ffd3451b273f98cd59ab else 0) else (if j < 396 then (if j = 394 then 0x803e29392b56dfeffd3352b1642193d29b4 else 0) else (if j = 396 then 0x803eb8b151595edffd345172b3a593d55b8 else 0))))))) else (if j < 476 then (if j < 467 then (if j < 451 then (if j < 449 then (if j < 442 then (if j = 440 then 0x80156539989e153b227e487ff551ee6adee else 0) else (if j = 442 then 0x8000a5da2c999316a72324fff725b27b1fe else 0)) else (if j < 450 then (if j = 449 then 0x800016463c8cda747b3b35fa2751c172a21 else 0) else (if j = 450 then 0x800016a21c8d5875b31834bce6cdc07660d else 0))) else (if j < 454 then (if j < 453 then (if j = 451 then 0x800016222691d764f35c34fab771ab75e1b else 0) else (if j = 453 then 0x8000164a368f61a3aaf93df8c781cc71e07 else 0)) else (if j < 455 then (if j = 454 then 0x800016564691d7745f54307d870dc271e13 else 0) else (if j < 466 then (if j = 455 then 0x8000162a3b8ed185738c30fb474da676a2c else 0) else (if j = 466 then 0x803bc66aa57f0fe5df5b24fff2f5ff6531d else 0))))) else (if j < 471 then (if j < 469 then (if j < 468 then (if j = 467 then 0x803d0672867ecd271f5723fff30e055db32 else 0) else (if j = 468 then 0x803ae61a83818f470b48277ff31a025f31e else 0)) else (if j < 470 then (if j = 469 then 0x803b869a937f8c66f35226bff31e0f6070f else 0) else (if j = 470 then 0x803ca66e9b800ca6ef51263ff2f20f61319 else 0))) else (if j < 473 then (if j < 472 then (if j = 471 then 0x803ac6129c838e86e3402a3ff2f610636fd else 0) else (if j = 472 then 0x803c264e6b814ad87b4025fff356135931e else 0)) else (if j < 474 then (if j = 473 then 0x803cd56e8383cf977f4927fff2f1fd5d732 else 0) else (if j < 475 then (if j = 474 then 0x803a45d682854e17df2a2bbff326115e2ff else 0) else (if j = 475 then 0x803c155e90864ed7933c2c7ff2da0b5ef13 else 0)))))) else (if j < 663 then (if j < 627 then (if j < 625 then (if j < 536 then (if j = 476 then 0x803e75ea97838c67275f2a3ff2c6055cf2e else 0) else (if j = 536 then 0x800056c7dd9f5b54c9127abff56a6041951 else 0)) else (if j < 626 then (if j = 625 then 0x800015f91cb159ea1a705ea4466a1d82688 else 0) else (if j = 626 then 0x800016751cb19999de635d25169e2181676 else 0))) else (if j < 659 then (if j < 629 then (if j = 627 then 0x8000166526b21969fa575e2556762a8226c else 0) else (if j = 629 then 0x800016190fb2d9ba46665e64e64a2782e7c else 0)) else (if j < 661 then (if j = 659 then 0x800016492d94e12abe305a25e74ea277de3 else 0) else (if j < 662 then (if j = 661 then 0x8000166d3492e2ba76205ae5576aa276de5 else 0) else (if j = 662 then 0x800016e10d9621bab61d5ca517baa4741d8 else 0))))) else (if j < 778 then (if j < 669 then (if j < 665 then (if j = 663 then 0x8000160d2c955f7ade5059665706a6771ee else 0) else (if j = 665 then 0x800017052995234a79f360e4180299739d2 else 0)) else (if j < 766 then (if j = 669 then 0x800016512895616a9a365da5274ea8749e7 else 0) else (if j < 767 then (if j = 766 then 0x803ff6298caa3bb6c8d012b2e7af915b99a else 0) else (if j = 767 then 0x803ff68587ae7bc628d4147157f37d6019d else 0)))) else (if j < 780 then (if j < 779 then (if j = 778 then 0x803ff6c95dae3cd4c53706b248179866d85 else 0) else (if j = 779 then 0x803ff5d5adab3b37b08e1c7137db7058db0 else 0)) else (if j < 781 then (if j = 780 then 0x803ff6d158b2fd44713509b14847816958a else 0) else (if j < 782 then (if j = 781 then 0x803ff7254bb13cd5f4da07b3480f856159c else 0) else (if j = 782 then 0x803ff7413eb4fd4598e109f26837706499f else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 251 oHint uHint (251+k)) 528 4 := by
  decide +kernel


theorem checked : Rows 251 252 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384))) (append_segment (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)) (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))))))

end Row251

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
