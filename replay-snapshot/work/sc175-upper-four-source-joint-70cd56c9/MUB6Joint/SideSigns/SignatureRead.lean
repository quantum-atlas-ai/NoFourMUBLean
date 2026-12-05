import MUB6Joint.SideSigns.Physical
import MUB6Joint.Mixed.CornerSides
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace MUB6Joint.SideSigns.SignatureRead
open NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2 Hadamard6
open Matrix
private noncomputable def cis (a : ℝ) : ℂ := Complex.exp ((a:ℂ)*Complex.I)

private theorem cis_add (a b : ℝ) : cis (a+b) = cis a*cis b := by
  simp only [cis,Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem cis_unit (a : ℝ) : Complex.normSq (cis a) = 1 := by
  simp [cis,Complex.normSq_eq_norm_sq,Complex.norm_exp]

def flat (i j : Fin 3) : Fin 9 := ⟨3*i.val+j.val, by omega⟩

/-- Take the complex exponential entrywise in the published order of a side block. -/
noncomputable def physicalBlock (v : Fin 9 → ℝ) : Mat3 := Matrix.of fun i j => cis (v (flat i j))

private noncomputable def normalized (x : Fin 4 → ℝ) : Mat3 :=
  !![1,1,1; 1,cis (x 0),cis (x 1); 1,cis (x 2),cis (x 3)]

private theorem relative (v : Fin 9 → ℝ) (i j : Fin 3) :
    normalized (freeAngles v) i j = cis (v (flat i j)-v (flat i 0)-v (flat 0 j)+v (flat 0 0)) := by
  fin_cases i <;> fin_cases j <;> simp [normalized, freeAngles, flat, cis]

private theorem normPsi (x : Fin 4 → ℝ) :
    psi (normalized x) = dephasedSignature (fun i => cis (x i)) := by
  simp [psi, permanent3_expand, Matrix.det_fin_three, Fin.prod_univ_three,
    normalized, dephasedSignature, star_mul]
  ring

/-- The published permutation/determinant definition has the computed four-phase signature,
even when the raw side block has arbitrary row and column phases. -/
theorem original_signature (v : Fin 9 → ℝ) :
    psi (physicalBlock v) = dephasedSignature (fun i => cis (freeAngles v i)) := by
  let r := fun i => cis (v (flat i 0))
  let c := fun j => cis (v (flat 0 j)-v (flat 0 0))
  have block : physicalBlock v = Matrix.of fun i j =>
      r i * normalized (freeAngles v) i j * c j := by
    ext i j
    change cis (v (flat i j)) = _ * normalized (freeAngles v) i j * _
    rw [relative, ← cis_add, ← cis_add]
    congr 1
    ring
  rw [block, NoFourMUBs.SeedAtlas.Mixed.psi_scale _ _ _ (fun i => cis_unit _) (fun j => cis_unit _), normPsi]

#print axioms original_signature
run_cmd do
  for ax in ← Lean.collectAxioms ``original_signature do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.SignatureRead
