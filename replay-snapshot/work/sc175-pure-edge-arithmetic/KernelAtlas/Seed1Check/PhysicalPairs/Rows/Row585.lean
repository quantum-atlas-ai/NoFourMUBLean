import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row585

private def oHint (j : Nat) : Nat := (if j < 747 then (if j = 706 then 0x5adf3ffcd147a364aeb1925a38947dd022c else 0) else (if j < 748 then (if j = 747 then 0x579e0c466013a3364a7c7c1d68d09dffd62 else 0) else (if j = 748 then 0x5b1e1a26f51d6366a630789ed8b0dfffd20 else 0)))

private def uHint (j : Nat) : Nat := (if j < 629 then (if j < 624 then (if j < 621 then (if j < 620 then (if j = 619 then 0x8000161e5f83d14b62264165e92414f027e else 0) else (if j = 620 then 0x800055c65a918edbfe073e65d95001f4a81 else 0)) else (if j < 622 then (if j = 621 then 0x8000162e4b91107bb1f7406569640af267a else 0) else (if j < 623 then (if j = 622 then 0x8003654a188c925cd60840a5192407ffe5b else 0) else (if j = 623 then 0x8000158a337f138bf23d40e578fc0dfb26b else 0)))) else (if j < 626 then (if j < 625 then (if j = 624 then 0x8003c576308a8f2d260e3de5791c03ffe67 else 0) else (if j = 625 then 0x8005250dfb85938d2e264224b8e024ffe4f else 0)) else (if j < 627 then (if j = 626 then 0x8000c5b21892cffcc6003d65195401fea69 else 0) else (if j < 628 then (if j = 627 then 0x8004859e1496cebd69e23e64e95406ffe5e else 0) else (if j = 628 then 0x80023599f884532cbe304164a8fc15ffe5a else 0))))) else (if j < 689 then (if j < 633 then (if j < 632 then (if j = 629 then 0x8007c535f08d91fd960642e4690028ffe47 else 0) else (if j = 632 then 0x800014d622944afe321743e4a8cc2bebe99 else 0)) else (if j < 643 then (if j = 633 then 0x800010f3ea6adaaa59e54b2579d938b69f4 else 0) else (if j < 644 then (if j = 643 then 0x800018e11095911853347858490870fddef else 0) else (if j = 644 then 0x80003955189c4d37db537bd7193455ffdfd else 0)))) else (if j < 692 then (if j < 690 then (if j = 689 then 0x800012ebc070d8da2da34ce4a9c53fb0210 else 0) else (if j < 691 then (if j = 690 then 0x800010e38892d97a89b94ca489ed48ae609 else 0) else (if j = 691 then 0x8001a133ff6758ca19fc4c6489e135b79f9 else 0))) else (if j < 708 then (if j = 692 then 0x800012377d8f547ae9b44ca35a0923b2e28 else 0) else (if j < 709 then (if j = 708 then 0x800018e1379e8bd7df5b7d16a92c6cf6e10 else 0) else (if j = 709 then 0x800017a505991158238476d8090c4cffe15 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 585 oHint uHint (585+k)) 192 6 := by
  decide +kernel


theorem checked : Rows 585 586 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row585

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
