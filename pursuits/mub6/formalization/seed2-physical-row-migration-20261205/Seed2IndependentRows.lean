import KernelAtlas.Seed2Check.PhysicalPairs.Rows.Row000
import KernelAtlas.Seed2Check.PhysicalPairs.Rows.Row756
import KernelAtlas.X.SC175.UpperPairs.IndependentMigration
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.Seed2Check.IndependentRows
open NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.Seed2Check.PhysicalPairs

namespace R000
def keepO : Nat := 0x1fffe000000000000000000000000000000ffe00000000000000000000000e0000001fffc0000000000000bff83f80000000000000000000000000000000000000000000000000000000000000000000000003fffc000000000000000
def keepU : Nat := 0x17fffe00017bffc0000000000000003ffe009054001fff80000001fffffffff200180000000003bffef7fbff0000001c0151c0080680bfffff9ee997e0001ffffffe007ffe007ffffc1fe80007fffff0000000007fc0001fdb800600000000
private theorem pass000 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 0 16 := by decide +kernel
private theorem pass016 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 16 16 := by decide +kernel
private theorem pass032 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 32 16 := by decide +kernel
private theorem pass048 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 48 16 := by decide +kernel
private theorem pass064 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 64 16 := by decide +kernel
private theorem pass080 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 80 16 := by decide +kernel
private theorem pass096 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 96 16 := by decide +kernel
private theorem pass112 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 112 16 := by decide +kernel
private theorem pass128 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 128 16 := by decide +kernel
private theorem pass144 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 144 16 := by decide +kernel
private theorem pass160 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 160 16 := by decide +kernel
private theorem pass176 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 176 16 := by decide +kernel
private theorem pass192 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 192 16 := by decide +kernel
private theorem pass208 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 208 16 := by decide +kernel
private theorem pass224 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 224 16 := by decide +kernel
private theorem pass240 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 240 16 := by decide +kernel
private theorem pass256 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 256 16 := by decide +kernel
private theorem pass272 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 272 16 := by decide +kernel
private theorem pass288 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 288 16 := by decide +kernel
private theorem pass304 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 304 16 := by decide +kernel
private theorem pass320 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 320 16 := by decide +kernel
private theorem pass336 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 336 16 := by decide +kernel
private theorem pass352 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 352 16 := by decide +kernel
private theorem pass368 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 368 16 := by decide +kernel
private theorem pass384 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 384 16 := by decide +kernel
private theorem pass400 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 400 16 := by decide +kernel
private theorem pass416 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 416 16 := by decide +kernel
private theorem pass432 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 432 16 := by decide +kernel
private theorem pass448 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 448 16 := by decide +kernel
private theorem pass464 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 464 16 := by decide +kernel
private theorem pass480 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 480 16 := by decide +kernel
private theorem pass496 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 496 16 := by decide +kernel
private theorem pass512 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 512 16 := by decide +kernel
private theorem pass528 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 528 16 := by decide +kernel
private theorem pass544 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 544 16 := by decide +kernel
private theorem pass560 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 560 16 := by decide +kernel
private theorem pass576 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 576 16 := by decide +kernel
private theorem pass592 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 592 16 := by decide +kernel
private theorem pass608 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 608 16 := by decide +kernel
private theorem pass624 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 624 16 := by decide +kernel
private theorem pass640 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 640 16 := by decide +kernel
private theorem pass656 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 656 16 := by decide +kernel
private theorem pass672 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 672 16 := by decide +kernel
private theorem pass688 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 688 16 := by decide +kernel
private theorem pass704 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 704 16 := by decide +kernel
private theorem pass720 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 720 16 := by decide +kernel
private theorem pass736 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 736 16 := by decide +kernel
private theorem pass752 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) 752 5 := by decide +kernel
private theorem bits : allNat (757-0) (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 0 (0+d)) = true := by
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

theorem migrated : ∃ row : NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.RowCert tab cfg pq t2cfg tq2 labs2 757 0,
    row.keepO = keepO ∧ row.keepU = keepU := by
  obtain ⟨r⟩ := Row000.checked 0 (by omega) (by omega)
  let row := NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.migrate (tb := tab) (c := cfg) (pq := pq) (t := t2cfg) (tq := tq2)
    (labs := labs2) (n := 757) (i := 0) (oR := orth) (uR := cross) keepO keepU r.orth r.unbiased r.valid bits
  exact ⟨row, rfl, rfl⟩
end R000

namespace R756
def keepO : Nat := 0x0
def keepU : Nat := 0x0
private theorem pass000 : segment (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 756 (756+d)) 0 1 := by decide +kernel
private theorem bits : allNat (757-756) (fun d => NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.agrees orth cross keepO keepU 756 (756+d)) = true := by
  simpa only [segment, Nat.zero_add] using pass000

theorem migrated : ∃ row : NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.RowCert tab cfg pq t2cfg tq2 labs2 757 756,
    row.keepO = keepO ∧ row.keepU = keepU := by
  obtain ⟨r⟩ := Row756.checked 756 (by omega) (by omega)
  let row := NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.Independent.migrate (tb := tab) (c := cfg) (pq := pq) (t := t2cfg) (tq := tq2)
    (labs := labs2) (n := 757) (i := 756) (oR := orth) (uR := cross) keepO keepU r.orth r.unbiased r.valid bits
  exact ⟨row, rfl, rfl⟩
end R756

#print axioms R000.migrated
#print axioms R756.migrated
run_cmd do
  for decl in [``R000.migrated, ``R756.migrated] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.Seed2Check.IndependentRows
