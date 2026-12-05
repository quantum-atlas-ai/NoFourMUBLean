import NoFourMUBs.L1.Existence
import NoFourMUBs.SeedAtlas.Seed
import Lean.Util.CollectAxioms

/-!
# Complete the prescribed, oppositely oriented two side matrices
Consume the native release's verified flatness certificate on the supplied rows.
-/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open ComplexConjugate Matrix Hadamard6 NoFourMUBs.Side NoFourMUBs.Step2 NoFourMUBs.Kronecker

namespace NoFourMUBs.SeedAtlas

open L1 L1.FlatCircuits

/-- The actual four free rows are kept fixed through the forced-D construction.
The horizontal negative and vertical positive T-imaginary parts correspond to
the published +1 orientation because Psi = -T. -/
theorem positiveMatched_of_specified_side_triples (p : Seed)
    (x y x' y' : Fin 3 → ℂ)
    (hx : ∀ j, Complex.normSq (x j) = 1) (hy : ∀ j, Complex.normSq (y j) = 1)
    (hx' : ∀ j, Complex.normSq (x' j) = 1) (hy' : ∀ j, Complex.normSq (y' j) = 1)
    (hs : sS x = sh (seedVec p)) (ht : sS y = th (seedVec p)) (hr : rS x y = rh (seedVec p))
    (hs' : sS x' = sv (seedVec p)) (ht' : sS y' = tv (seedVec p)) (hr' : rS x' y' = rv (seedVec p))
    (horizontal : (TS x y).im < 0) (vertical : 0 < (TS x' y').im) :
    let H := completion (Em (seedVec p)) (sideMat x y) (sideMat x' y')ᵀ
    Hadamard6.IsHadamard H ∧ 0 < seedR p ∧ MatchedO 1 p H := by
  let ρ := seedVec p
  have hu : ∀ i, Complex.normSq (ρ i) = 1 := fun i => Circle.normSq_coe _
  have hne : hS x y ≠ 0 := by
    intro h
    have : (TS x y).im = 0 := by simp [TS,h]
    exact (ne_of_lt horizontal) this
  have vne : hS x' y' ≠ 0 := by
    intro h
    have : (TS x' y').im = 0 := by simp [TS,h]
    exact (ne_of_gt vertical) this
  have rs := RS_eq_im_sq hx hy hne
  simp only [hs,ht,hr,L1.RS_eq] at rs
  have strict : Strict ρ := ⟨hu,by
    change 0 < gR (sh (seedVec p)) (th (seedVec p)) (rh (seedVec p))
    rw [rs]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero (ne_of_lt horizontal))⟩
  obtain ⟨h1,h2⟩ := TS_root hx hy hne
  obtain ⟨v1,v2⟩ := TS_root hx' hy' vne
  obtain ⟨eg,ee,ec⟩ := hv_eq hu
  simp only [hs,ht,hr,gS_eq,etaS_eq,chiS_eq] at h1 h2
  simp only [hs',ht',hr',gS_eq,etaS_eq,chiS_eq] at v1 v2
  change gG (sv (seedVec p)) (tv (seedVec p)) (rv (seedVec p)) = _ at eg
  change gEta (sv (seedVec p)) (tv (seedVec p)) (rv (seedVec p)) = _ at ee
  change gChi (sv (seedVec p)) (tv (seedVec p)) (rv (seedVec p)) = _ at ec
  rw [eg,ee] at v1
  rw [ec] at v2
  have hc : TS x' y' = conj (TS x y) := by
    rcases eq_or_eq_conj_of_roots v1 v2 h1 h2 with same | opposite
    · rw [same] at vertical; linarith
    · exact opposite
  let B := sideMat x y
  let C := (sideMat x' y')ᵀ
  have hB0 : ∀ j, B 0 j = 1 := fun _ => rfl
  have hC0 : ∀ j, C j 0 = 1 := fun _ => rfl
  have sb : sideSignature B = TS x y := sig_rows B hB0
  have sc : sideSignature C = TS x' y' := sig_cols C hC0
  have db : IsUnit B.det := det_ne_of_sig (by rw [sb];exact ne_of_lt horizontal)
  have dc : IsUnit C.det := det_ne_of_sig (by rw [sc];exact ne_of_gt vertical)
  have eu : EntrywiseUnit (Em ρ) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [Em,Hadamard6.corner,hu]
  have w := W_zero strict F_valid hx hy hx' hy' hs ht hr hs' ht' hr' rfl hc h1 h2 db
  have had := (flat_of_W (Em ρ) B C eu (horiz_cand strict hx hy hs ht hr)
    (vert_cand strict hx' hy' hs' ht' hr') db dc w).2
  have deph : Dephased (completion (Em ρ) B C) := by
    constructor
    · intro j; rcases j with j|j
      · fin_cases j <;> rfl
      · rfl
    · intro i; rcases i with i|i
      · fin_cases i <;> rfl
      · rfl
  have hp : 0 < osgn (1:ℤˣ)*(psi (rightBlock (completion (Em ρ) B C))).im := by
    change 0 < osgn (1:ℤˣ)*(psi B).im
    simp [osgn,psi_eq,sb]; exact horizontal
  have hn : 0 < -osgn (1:ℤˣ)*(psi (lowerBlock (completion (Em ρ) B C))).im := by
    change 0 < -osgn (1:ℤˣ)*(psi C).im
    simpa [osgn,psi_eq,sc] using vertical
  exact ⟨had,matchedO_of_signs had deph rfl hp hn⟩

run_cmd
  for ax in (← Lean.collectAxioms ``positiveMatched_of_specified_side_triples) do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in the specified side completion"
#print axioms positiveMatched_of_specified_side_triples

end NoFourMUBs.SeedAtlas
