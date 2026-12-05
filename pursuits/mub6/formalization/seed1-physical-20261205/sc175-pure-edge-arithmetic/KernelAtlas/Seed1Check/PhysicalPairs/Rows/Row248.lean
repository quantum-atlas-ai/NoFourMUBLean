import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row248

private def oHint (j : Nat) : Nat := (if j < 604 then (if j < 528 then (if j < 525 then (if j < 491 then (if j = 400 then 0xae92a757ff3b72b3553c3f3596e75d51954 else 0) else (if j < 492 then (if j = 491 then 0xa5116ffdef41edb614aa691b999f828f08c else 0) else (if j = 492 then 0xa6111ffdf539ebd620df6e5a9a037492c6d else 0))) else (if j < 526 then (if j = 525 then 0x466e4ffd1697c5445f1d5be38818d07f38f else 0) else (if j < 527 then (if j = 526 then 0x47accffd09974bc36efd6263a810ce85f5e else 0) else (if j = 527 then 0x46ecdffca597cb74bb1166a437fcbe7cb7d else 0)))) else (if j < 600 then (if j < 530 then (if j = 528 then 0x47ed7ffcf8938ae403096d613814c27db84 else 0) else (if j < 599 then (if j = 530 then 0x42ea1ffcbf910e843f026264a7c8ba82f7f else 0) else (if j = 599 then 0x4a2e7ffd0e9c469462fb6d1f98c0d37ab6e else 0))) else (if j < 602 then (if j < 601 then (if j = 600 then 0x456acffce5988ae422fc58a52830d886f57 else 0) else (if j = 601 then 0x46ec7ffcea988ca3eaeb70e08874bb7ff67 else 0)) else (if j < 603 then (if j = 602 then 0x47ac7ffd3097475412f7675f7890df80771 else 0) else (if j = 603 then 0x446b7ffcf594cad472ed6d5fc880c07d782 else 0))))) else (if j < 706 then (if j < 607 then (if j < 605 then (if j = 604 then 0x47ad0ffd399d86b40edf6e1db914dc80355 else 0) else (if j < 606 then (if j = 605 then 0x43696ffcea93cfc386e465e3181cbd8775f else 0) else (if j = 606 then 0x452a1ffcef9a0cb3f6da642248a0ce86348 else 0))) else (if j < 697 then (if j < 693 then (if j = 607 then 0x406b9ffd169acc2396d5709dc8e4ad82f7a else 0) else (if j = 693 then 0x89462f947f51591d9d63ffccf5518ccd51f else 0)) else (if j < 698 then (if j = 697 then 0x8d456f54ca3d990ddd69ffcc35a9a8d04ec else 0) else (if j = 698 then 0x90c8bedca24ada0d7185ffcd55e5a3be119 else 0)))) else (if j < 747 then (if j < 712 then (if j = 706 then 0xa14def14ac459e2c697effd204e1caa9933 else 0) else (if j < 746 then (if j = 712 then 0x43d545dbff335188fe716f61d730b795f52 else 0) else (if j = 746 then 0xa60e5e64fb3c9efcb55fffd4b3f1cbab93a else 0))) else (if j < 749 then (if j < 748 then (if j = 747 then 0xa88eff8ce524e02c8980ffd354d5dba990e else 0) else (if j = 748 then 0xa60fee711036600c5d65ffd33475cfa5943 else 0)) else (if j < 774 then (if j = 749 then 0xaa107df14629a07ccd60ffd4d459cea353a else 0) else (if j = 774 then 0x40976753ff239237c2944de7e77cdc91752 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 410 then (if j < 310 then (if j < 277 then (if j < 272 then (if j < 267 then (if j = 266 then 0x80001d823b4ba0553de6aaa84519e659241 else 0) else (if j < 269 then (if j = 267 then 0x80001d9e104c6194de0aaba78501ec58e4a else 0) else (if j = 269 then 0x80001d722345e045adfdaa286505e858649 else 0))) else (if j < 275 then (if j < 274 then (if j = 272 then 0x80001851b2855ae52726356b9a3a3a6d9f7 else 0) else (if j = 274 then 0x80001961b478a94266e0326d19ee53695fa else 0)) else (if j < 276 then (if j = 275 then 0x800018adcc77e6240ebf33ad49e64e6b5ef else 0) else (if j = 276 then 0x80001845bf879ed6aa7734aaaa863a70de9 else 0)))) else (if j < 283 then (if j < 279 then (if j < 278 then (if j = 277 then 0x8000196dc47566c4568638ec59e64d6aded else 0) else (if j = 278 then 0x80001929a06f2f7286bf30ad89ee62659fb else 0)) else (if j < 280 then (if j = 279 then 0x8000194da982b4d2122b2bac5a5a5f6b1f4 else 0) else (if j = 280 then 0x8000190dc782ef4435ea30abaa664f6ede9 else 0))) else (if j < 291 then (if j < 285 then (if j = 283 then 0x8000198dd270b0e2725f30ae09b668695ec else 0) else (if j = 285 then 0x800019a5928cfc6101d328eb7a567c69df5 else 0)) else (if j < 309 then (if j = 291 then 0x800019e9857bf592ba0d316b5a526868df0 else 0) else (if j = 309 then 0x800018bded6f6f346e1a32ade9c25b6b9e5 else 0))))) else (if j < 359 then (if j < 355 then (if j < 312 then (if j = 310 then 0x800018ddf177f63411962e6d49f6676d5e0 else 0) else (if j < 347 then (if j = 312 then 0x8000191dbf86b7b4216230aa8a865a6d5ec else 0) else (if j = 347 then 0x800017d97d80deea79fb6f5a95966396277 else 0))) else (if j < 357 then (if j < 356 then (if j = 355 then 0x800014468f976cbb685a08b7ea99dfa3156 else 0) else (if j = 356 then 0x8000154a788eb0e944990fb5da81f3a015b else 0)) else (if j < 358 then (if j = 357 then 0x800015226f9a6318599804b88aa5d7a1d63 else 0) else (if j = 358 then 0x800013daae8b6e4b80650cf83a45e6a1954 else 0)))) else (if j < 403 then (if j < 395 then (if j < 389 then (if j = 359 then 0x80001532428bacb8157112b56a8de19f965 else 0) else (if j = 389 then 0x803b58612b595b1ffda732b48521a4e5d69 else 0)) else (if j < 397 then (if j = 395 then 0x803c181d0c67de2ffd6c2af724bd98ea172 else 0) else (if j = 397 then 0x803ea7cd593da6bffd563974d4e57de4181 else 0))) else (if j < 405 then (if j < 404 then (if j = 403 then 0x803c0829b553d60ffd8b339c5a89b3fe924 else 0) else (if j = 404 then 0x803ac869dc4f16affd5a359a6abdc2f8138 else 0)) else (if j < 409 then (if j = 405 then 0x803b4845c05f8efffdbd2f9cfaa5c4f9d26 else 0) else (if j = 409 then 0x803b48f5a354126ffda5325c8ab5bff752c else 0)))))) else (if j < 639 then (if j < 452 then (if j < 414 then (if j < 411 then (if j = 410 then 0x8039f909cb4e937ffd7b371a5ad9ccefd43 else 0) else (if j < 412 then (if j = 411 then 0x803af8fd82648c8ffde52bdd4afdc8f6526 else 0) else (if j = 412 then 0x803c28b98067ca4ffe112b5f2aa9c0fa516 else 0))) else (if j < 444 then (if j < 441 then (if j = 414 then 0x803c48616f69119ffdbb335d8a65b0fc12a else 0) else (if j = 441 then 0x800015ea169060a7e22c10b5fa59cfa017e else 0)) else (if j < 448 then (if j = 444 then 0x800015425cc25597a60b571fbcbd9376a0d else 0) else (if j = 448 then 0x800014863ece93287e1a561f9cc98e77a10 else 0)))) else (if j < 618 then (if j < 457 then (if j < 456 then (if j = 452 then 0x800016d20d88e6950a7010f4fa6de49b588 else 0) else (if j = 456 then 0x8000159e4abcd2d82a2655a08c3d9b78a16 else 0)) else (if j < 505 then (if j = 457 then 0x800014be65c554f74e36585fbcb58f74617 else 0) else (if j = 505 then 0x8000149238b31927fe4858210be18e7b21d else 0))) else (if j < 637 then (if j < 636 then (if j = 618 then 0x803ffc39cc9bd6077d717f0b2cbd7ca421e else 0) else (if j = 636 then 0x803ffabab829f6e49d5ed2c7dd15e850dc1 else 0)) else (if j < 638 then (if j = 637 then 0x803ffb8e8f43b0350140d6c77ce1f450dbd else 0) else (if j = 638 then 0x803ffb02f2183a857ce9cb857d91fc511d2 else 0))))) else (if j < 707 then (if j < 643 then (if j < 641 then (if j < 640 then (if j = 639 then 0x803ffa22c40c3db5f12bcac81d7dec4ddc9 else 0) else (if j = 640 then 0x803ffbca8d287366a505d086ed6e054c5bb else 0)) else (if j < 642 then (if j = 641 then 0x803ffa66532e36261571d2cabcf9ea4a9b2 else 0) else (if j = 642 then 0x803ffb8a5e2d70c4edc5d9092cf9ec4e1a6 else 0))) else (if j < 645 then (if j < 644 then (if j = 643 then 0x803ffba21e436e15f98fd90a2cc1f74b9a3 else 0) else (if j = 644 then 0x803ffc6e35442924bde4de889cc5f84f197 else 0)) else (if j < 671 then (if j = 645 then 0x803ffbdec01eb344d969d6059d4df350dc2 else 0) else (if j = 671 then 0x80001845a18a3037b538a0894afe6a759ea else 0)))) else (if j < 735 then (if j < 726 then (if j < 724 then (if j = 707 then 0x803ffa769641b403fd85de089c81eb4ddb7 else 0) else (if j = 724 then 0x800015b586c2197aa5c24e6b6901b6b654a else 0)) else (if j < 729 then (if j = 726 then 0x800014bdbcbe99eb3daa4e6ad8fdb1ba94a else 0) else (if j = 729 then 0x80001601eea9d7eaf9aa4e6a28fdb1ba157 else 0))) else (if j < 738 then (if j < 737 then (if j = 735 then 0x8000160a519e55db1d8d4b2ab945aab8955 else 0) else (if j = 737 then 0x800014ce31b4d59be972486bb959a0be53f else 0)) else (if j < 739 then (if j = 738 then 0x8000145e7e9c973be5884c6a1949a3bdd4c else 0) else (if j = 739 then 0x800016425596d9bb21594d69794dadb9d55 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 248 oHint uHint (248+k)) 528 7 := by
  decide +kernel


theorem checked : Rows 248 249 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384))) (append_segment (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)) (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))))))

end Row248

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
