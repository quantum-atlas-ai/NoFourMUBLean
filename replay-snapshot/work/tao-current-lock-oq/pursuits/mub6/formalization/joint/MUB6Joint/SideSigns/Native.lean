import MUB6Joint.SideSigns.Physical
import MUB6Joint.Mixed.FourierChecked
import NoFourMUBs.SeedAtlas.Transfer
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace MUB6Joint.SideSigns
open NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2 Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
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
  rw [block, psi_scale _ _ _ (fun i => cis_unit _) (fun j => cis_unit _), normPsi]

/-- Row and column phases preserve the two particular side signatures used by the upstream matching predicate. -/
theorem representative_signatures {D K : Mat6} (rephase : RowColEquiv D K) :
    psi (rightBlock D) = psi (rightBlock K) ∧ psi (lowerBlock D) = psi (lowerBlock K) := by
  obtain ⟨r,c,hr,hc,h⟩ := rephase
  constructor
  · have eq : rightBlock K = Matrix.of fun i j => r (.inl i)*rightBlock D i j*c (.inr j) := by
      ext i j
      exact h _ _
    rw [eq,psi_scale _ _ _ (fun _ => hr _) (fun _ => hc _)]
  · have eq : lowerBlock K = Matrix.of fun i j => r (.inr i)*lowerBlock D i j*c (.inl j) := by
      ext i j
      exact h _ _
    rw [eq,psi_scale _ _ _ (fun _ => hr _) (fun _ => hc _)]

/-- For any actual Hadamard in a positively oriented pilot chart, strictness and the original
matching relation follow directly from the two signed physical side blocks. -/
theorem matched_from_physical {D K : Mat6} {p : Seed} (had : Hadamard6.IsHadamard D)
    (deph : Dephased D) (lead : leadingBlock D = seedCorner p) (rephase : RowColEquiv D K)
    (right : 0 < (psi (rightBlock K)).im) (lower : (psi (lowerBlock K)).im < 0) :
    0 < seedR p ∧ RepO 1 p K := by
  obtain ⟨hB, hC⟩ := representative_signatures rephase
  have hb : 0 < osgn (1 : ℤˣ) * (psi (rightBlock D)).im := by simpa [osgn,hB] using right
  have hc : 0 < -osgn (1 : ℤˣ) * (psi (lowerBlock D)).im := by simpa [osgn,hC] using lower
  obtain ⟨hp,hm⟩ := matchedO_of_signs had deph lead hb hc
  exact ⟨hp,D,had,hm,rephase⟩

#print axioms original_signature
#print axioms matched_from_physical
end MUB6Joint.SideSigns

namespace MUB6Joint.SideSigns
open NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2 Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Matrix

private def blockRow (lower : Bool) (i : Fin 3) : I6 := if lower then .inr i else .inl i
private def blockCol (lower : Bool) (j : Fin 3) : I6 := if lower then .inl j else .inr j
private def noise (lower : Bool) (ν : RMat6) (h : Fin 9) : ℝ :=
  ν (blockRow lower ⟨h.val/3,by omega⟩) (blockCol lower ⟨h.val%3,by omega⟩)

/-- Every entry in the physical side block is among the bounded normal coordinates. -/
private theorem entry_frob (ν : RMat6) (i j : I6) : |ν i j| ≤ frob ν := by
  rw [frob_eq_sqrt]
  apply Real.abs_le_sqrt
  unfold sumsq
  apply le_trans (Finset.single_le_sum (f := fun j => (ν i j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun i => ∑ j, (ν i j)^2)
    (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The original 6 by 6 phase matrix uses exactly the nine coordinates supplied to the side verifier. -/
private theorem block_eq (s : Witness) (lo : Bool) (w : Fin 4 → ℝ) (ν : RMat6) :
    let Y := MixedFourier.center s + tang (MixedFourier.dirs s) w + ν
    (if lo then lowerBlock (phaseMat Y) else rightBlock (phaseMat Y)) =
      physicalBlock (physical s lo w (noise lo ν)) := by
  cases lo <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rightBlock,lowerBlock,phaseMat,MixedFourier.center,MixedFourier.dirs,tang,
      physicalBlock,physical,noise,blockRow,blockCol,cis,flat,rowIdx,colIdx,
      Fin.sum_univ_four, mul_comm] <;> rfl

/-- A proven pointwise sine bound implies the native imaginary signature inequality on the full physical tube. -/
theorem raw_side (s : Witness) (lo : Bool) (w : Fin 4 → ℝ) (ν : RMat6)
    (hw : wnorm w ≤ (s.radius:ℝ)) (hn : frob ν ≤ (s.normal:ℝ))
    (cert : ∀ (w : Fin 4 → ℝ) (v : Fin 9 → ℝ), (∀ i, |w i| ≤ (s.radius:ℝ)) →
      (∀ j, |v j| ≤ (s.normal:ℝ)) →
      (1:ℝ)/20 < (if lo then -1 else 1) * (dephasedSignature
        (fun i => Complex.exp ((freeAngles (physical s lo w v) i:ℂ)*Complex.I))).im) :
    let Y := MixedFourier.center s + tang (MixedFourier.dirs s) w + ν
    (1:ℝ)/20 < (if lo then -1 else 1) *
      (psi (if lo then lowerBlock (phaseMat Y) else rightBlock (phaseMat Y))).im := by
  have bound (i : Fin 4) : |w i| ≤ (s.radius:ℝ) := by
    apply le_trans _ hw
    apply Real.abs_le_sqrt
    exact Finset.single_le_sum (f := fun j => w j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have phys := cert w (noise lo ν) bound (fun j => (entry_frob ν _ _).trans hn)
  dsimp only
  rw [block_eq, original_signature]
  exact phys

#print axioms raw_side
end MUB6Joint.SideSigns
