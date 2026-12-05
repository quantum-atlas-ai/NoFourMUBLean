import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row059

private def oHint (j : Nat) : Nat := (if j < 160 then (if j < 153 then (if j < 142 then (if j < 129 then (if j = 128 then 0x5876136259ff6ce25175006dc80af16f27d else 0) else (if j < 130 then (if j = 129 then 0x59b693a659ff6f11bd67006b48aafe69e86 else 0) else (if j = 130 then 0x4f74937262fb2cf101cd006e1722ce7ee97 else 0))) else (if j < 151 then (if j < 143 then (if j = 142 then 0x808a0d86032a8c06afb1753ff2d4a6a5248 else 0) else (if j = 143 then 0x7a896e29e01e8cd71bb9777ff2a089b9e18 else 0)) else (if j < 152 then (if j = 151 then 0x8389cdc5ce2a89e76fc97b3ff2d096aea1b else 0) else (if j = 152 then 0x4ff2b4da5ef6ac2049c4006da71aa47f2c9 else 0)))) else (if j < 156 then (if j < 154 then (if j = 153 then 0x553434ba4af62e9035c1006c0822c07ae96 else 0) else (if j < 155 then (if j = 154 then 0x552ef6062de36b10061a10ac07428386e99 else 0) else (if j = 155 then 0x52ed764e51daea00061716ea76da6287ad1 else 0))) else (if j < 158 then (if j < 157 then (if j = 156 then 0x5568776e1fc326700698296a464e3191eb3 else 0) else (if j = 157 then 0x53aaa69e27d16850066e216b466255902a2 else 0)) else (if j < 159 then (if j = 158 then 0x4e2ea58e5ae169d00627116c265e6c8b2d3 else 0) else (if j = 159 then 0x4df1e50e38ec2b202a1f006ed6caaf87e9c else 0))))) else (if j < 198 then (if j < 163 then (if j < 161 then (if j = 160 then 0x54b4645231fb2f3049d1006c781aed7be60 else 0) else (if j < 162 then (if j = 161 then 0x532b467645d5e98006331e6a16aa658a2b8 else 0) else (if j = 162 then 0x546c763e38d4ea7006451d2a66ea6c8c298 else 0))) else (if j < 196 then (if j < 164 then (if j = 163 then 0x51a986ea46c5e750067a2629c6223890ed2 else 0) else (if j = 164 then 0x55a8e7623ac4e760066a27a916923f8d2c3 else 0)) else (if j < 197 then (if j = 196 then 0x85cb7ce2123749c73b9471bff35cde98a2d else 0) else (if j = 197 then 0x82ca1cee042f4ef6779e757ff304ae9ea4d else 0)))) else (if j < 201 then (if j < 199 then (if j = 198 then 0x89cb9c6a2f32ce566b92723ff3acd094a35 else 0) else (if j < 200 then (if j = 199 then 0x81ca5d25fa2ace770395757ff334afac20a else 0) else (if j = 200 then 0x83093d6dd9240f96a7c57bbff2f87eaf625 else 0))) else (if j < 205 then (if j < 204 then (if j = 201 then 0x824add8a14228c5703a8743ff350b0ace05 else 0) else (if j = 204 then 0x7dc9ae31bc1f0b17fbbc7abff2e48ec21d4 else 0)) else (if j < 206 then (if j = 205 then 0x878b5d3a0a2ec9274bb274fff368c5a1a13 else 0) else (if j = 206 then 0x8d4b4c4df73b8d270b9777bff3b8ca99a0e else 0))))))

private def uHint (j : Nat) : Nat := (if j < 432 then (if j < 394 then (if j < 312 then (if j < 280 then (if j < 251 then (if j < 238 then (if j = 88 then 0x803ff9b199b7a103024c88e1f245acdfe03 else 0) else (if j < 241 then (if j = 238 then 0x803655b968a5da958b867094b5a5fc637ff else 0) else (if j = 241 then 0x80371541238edde743a2739495b1f5617ff else 0))) else (if j < 259 then (if j = 251 then 0x803ff0a73a7f38d5c1a065188abbd367cbf else 0) else (if j < 276 then (if j = 259 then 0x803ff23d50d4771655cd63599af7e95e4bb else 0) else (if j = 276 then 0x800014561d9d5c9ef8ce5a23d849fad150c else 0)))) else (if j < 308 then (if j < 284 then (if j = 280 then 0x8000151a1497a20d00e55da36859faca11d else 0) else (if j < 298 then (if j = 284 then 0x800015b5f79627faed0a6122885a06c2130 else 0) else (if j = 298 then 0x8000170949aae619758a8e57a8a1bd5d6f2 else 0))) else (if j < 309 then (if j = 308 then 0x8003033e4995dbaffcd65ce41811fad090e else 0) else (if j < 310 then (if j = 309 then 0x80001486398ca1fd80f25ea40821facb916 else 0) else (if j = 310 then 0x8000154a308c644c80e85fe3b829f9c7127 else 0))))) else (if j < 382 then (if j < 379 then (if j < 333 then (if j = 312 then 0x800015420696653cb4cf5ce2984a03cb522 else 0) else (if j < 336 then (if j = 333 then 0x800016a950a660db2d958c57985dc75df01 else 0) else (if j = 336 then 0x800015e576a657ecf1be89175845d161b00 else 0))) else (if j < 380 then (if j = 379 then 0x8000199e798f1854d62786aa5809257ca26 else 0) else (if j < 381 then (if j = 380 then 0x800019b6a6791c84ee058aab47d92d76e21 else 0) else (if j = 381 then 0x80001a02c98bda93a9f389ab77e1167d61e else 0)))) else (if j < 390 then (if j < 383 then (if j = 382 then 0x800019c6af8f189529cd832b58192c7ea10 else 0) else (if j < 389 then (if j = 383 then 0x800019bee67b5e4449c7896c87d12579212 else 0) else (if j = 389 then 0x800018ce5a8919c56e5685aa28152e7962f else 0))) else (if j < 392 then (if j < 391 then (if j = 390 then 0x800018ea646ddfa6222a8b2a67f54171a28 else 0) else (if j = 391 then 0x800018f6b18d5b63ea2985abd7f9167c626 else 0)) else (if j < 393 then (if j = 392 then 0x800017ce6c899d750661852ab825267962c else 0) else (if j = 393 then 0x800018a68474a164d6368ceae7f1287362c else 0)))))) else (if j < 412 then (if j < 405 then (if j < 397 then (if j < 395 then (if j = 394 then 0x8000194e507d5ca6021c892998254175a22 else 0) else (if j < 396 then (if j = 395 then 0x800018ce679a98d48e4882a9f855237ee24 else 0) else (if j = 396 then 0x800018da8a899a25a60c822b2825357b21a else 0))) else (if j < 403 then (if j = 397 then 0x800018f2976be195361b8bea6829526ca1b else 0) else (if j < 404 then (if j = 403 then 0x8000180a476fe78699d278e897c57d96dca else 0) else (if j = 404 then 0x800018ae6f7226363da37b2887d1818f5d9 else 0)))) else (if j < 408 then (if j < 406 then (if j = 405 then 0x800018626c7d60e5e5fb7caa17ed5f8cde0 else 0) else (if j < 407 then (if j = 406 then 0x800019268f82208505cf80e9880159861f3 else 0) else (if j = 407 then 0x8000184a5480e585c1ca7ce8580167921d9 else 0))) else (if j < 410 then (if j < 409 then (if j = 408 then 0x8000182a478361658a297e29b7ed4c921dd else 0) else (if j = 409 then 0x80001922356be396f1d87ce8c7d97f941bb else 0)) else (if j < 411 then (if j = 410 then 0x800019a2636e22369dab7f2867f98b8a9ca else 0) else (if j = 411 then 0x8000196a567e5dd5ba088269c805568b5d5 else 0))))) else (if j < 425 then (if j < 415 then (if j < 413 then (if j = 412 then 0x800018ce377a1e167e2c7e6a37f15e915c5 else 0) else (if j < 414 then (if j = 413 then 0x800018ba5a909bc4fa3d826a58313989de6 else 0) else (if j = 414 then 0x8000185a1a7be4271dd57a67f82986955b2 else 0))) else (if j < 423 then (if j = 415 then 0x800018fa327ea486c5987c264875a68adbc else 0) else (if j < 424 then (if j = 423 then 0x8034779fff5da18535407ab607a94c8ed45 else 0) else (if j = 424 then 0x803416dfff572305496d7bb6a7b5458f539 else 0)))) else (if j < 428 then (if j < 426 then (if j = 425 then 0x803527afff59e095cd3479f7d7ad3d8a94a else 0) else (if j < 427 then (if j = 426 then 0x8035c77fff5a6085d1407bf877953f8f527 else 0) else (if j = 427 then 0x803577d7ff61e08535307c7817953b8f92f else 0))) else (if j < 430 then (if j < 429 then (if j = 428 then 0x8035078fff5c61d4996b7c3757954194922 else 0) else (if j = 429 then 0x8035671bff53213631537bb8f7a93a8c52d else 0)) else (if j < 431 then (if j = 430 then 0x8035678bff5ae0f59d3f7c78f7a1328d133 else 0) else (if j = 431 then 0x80357703ff5ca2053d617e7917953292914 else 0))))))) else (if j < 636 then (if j < 464 then (if j < 458 then (if j < 436 then (if j < 433 then (if j = 432 then 0x803727e7ff5a1e068d1f7c7b1781338b91c else 0) else (if j < 434 then (if j = 433 then 0x8036279fff4b6005d57a7c3a27893391d11 else 0) else (if j = 434 then 0x8036d84fff539e7599557bfab7792b9091a else 0))) else (if j < 437 then (if j = 436 then 0x8036f7afff619ff4b5667dfa17792f96d00 else 0) else (if j < 439 then (if j = 437 then 0x8038278bff60de06013e7e7bb77130928f6 else 0) else (if j = 439 then 0x803777a3ff539f3561817e7bd76d26968f0 else 0)))) else (if j < 461 then (if j < 459 then (if j = 458 then 0x80001a4a198adc58993d9d20b88d398c9f3 else 0) else (if j < 460 then (if j = 459 then 0x800019b6469d1668a54c98dfc8cd4189a06 else 0) else (if j = 460 then 0x800018de1f9d5669318395de890d5289e05 else 0))) else (if j < 462 then (if j = 461 then 0x800019ba05a3d6c9354599ddf9053f8a213 else 0) else (if j < 463 then (if j = 462 then 0x8000199643861a58159599e118a952891e9 else 0) else (if j = 463 then 0x8000198a3da192d87d8f995e19055286a0c else 0))))) else (if j < 625 then (if j < 575 then (if j < 508 then (if j = 464 then 0x800019461b89dbc8d57a97a0a8c14d8b9ee else 0) else (if j < 551 then (if j = 508 then 0x800019ba1f9995c91d6b9a5eb8d54b8b200 else 0) else (if j = 551 then 0x800019c16a9ae2a5aa268757d91e4671615 else 0))) else (if j < 620 then (if j = 575 then 0x803ff85257374bcc82d59eea02a402dbacf else 0) else (if j < 624 then (if j = 620 then 0x80001975aa5d21f7ae839f1884c9fe9ea51 else 0) else (if j = 624 then 0x800019a18f4ea2391e6ba09724de0c9de53 else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0x8000192d384be728f6a3a216647e0e9be76 else 0) else (if j < 627 then (if j = 626 then 0x800019e9435f64c86a65a297e4920c99e61 else 0) else (if j = 627 then 0x800019e95b62e1c9c217a0d7f4fa1797a4b else 0))) else (if j < 630 then (if j < 629 then (if j = 628 then 0x80001aa0e439ad98fa7da694d42a2799283 else 0) else (if j = 629 then 0x8000197d2e54246a5e49a1d6a4da1c9865d else 0)) else (if j < 631 then (if j = 630 then 0x800019c13e566407f2c5a21494d23c9466d else 0) else (if j = 631 then 0x80001ad9253be7e96666a4d314ca5192a6e else 0)))))) else (if j < 712 then (if j < 642 then (if j < 639 then (if j < 637 then (if j = 636 then 0x8000158aa34829e8b615522a94ea3ba1216 else 0) else (if j < 638 then (if j = 637 then 0x80001646765ce4e90dfb58a9853e299ce1d else 0) else (if j = 638 then 0x800015ded733ad3991b44d6b847e2fa722a else 0))) else (if j < 640 then (if j = 639 then 0x80001502ca2d2f599deb4b2b94763da921c else 0) else (if j < 641 then (if j = 640 then 0x80001652914826aa41c9522a94da1fa362f else 0) else (if j = 641 then 0x80001516734f28498e2a52ea84f234a2e12 else 0)))) else (if j < 658 then (if j < 643 then (if j = 642 then 0x800015ee724ea598de4f5369f54a399d217 else 0) else (if j < 645 then (if j = 643 then 0x80001612485fe2e9962858a96556249ce1e else 0) else (if j = 645 then 0x8000167aa93e6828fa07502a15163b9ee25 else 0))) else (if j < 709 then (if j < 707 then (if j = 658 then 0x803b1531d963510ffe398da5d384b0cb6b1 else 0) else (if j = 707 then 0x8000150a885ae6c86e49566a751e3b9d60a else 0)) else (if j < 711 then (if j = 709 then 0x800014ae5a5e64a8fe7c562a553e379d608 else 0) else (if j = 711 then 0x803ffd194a59243492a863740618f4a8e19 else 0))))) else (if j < 770 then (if j < 765 then (if j < 763 then (if j = 712 then 0x803ffacd1978e4754eba667445a8ffa6e21 else 0) else (if j < 764 then (if j = 763 then 0x803f7ffdcb1be5a3f6735af2c6a906a9619 else 0) else (if j = 764 then 0x80379ffe1a03e3b4967b5fee370953a2605 else 0))) else (if j < 768 then (if j = 765 then 0x80342ffe20066544b24962ab87656aa09fe else 0) else (if j < 769 then (if j = 768 then 0x803ffcf58b4d23c50a8a5e33564909a6624 else 0) else (if j = 769 then 0x803fff11932f613452cb5e34264107aba07 else 0)))) else (if j < 773 then (if j < 771 then (if j = 770 then 0x803ffcbd7a50df652ad95d7475e518a9214 else 0) else (if j < 772 then (if j = 771 then 0x803ffbe16f6661551ea962b2e620feaf609 else 0) else (if j = 772 then 0x803ffeddb029a1651a995b3286cd06b21ef else 0))) else (if j < 776 then (if j < 775 then (if j = 773 then 0x803ffc8db7471ea5aaba5973164525aaa0e else 0) else (if j = 775 then 0x803ffe1da34ea313a68660b23668f1afa17 else 0)) else (if j < 777 then (if j = 776 then 0x803ffe7dd4319ef46ec15732d65d23abe13 else 0) else (if j = 777 then 0x803fff49f0282323e675527146dd2da7e25 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 59 oHint uHint (59+k)) 720 4 := by
  decide +kernel


theorem checked : Rows 59 60 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row059

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
