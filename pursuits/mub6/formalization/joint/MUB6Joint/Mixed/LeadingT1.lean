import MUB6Joint.Mixed.EdgeXAtlas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace MUB6Joint.LeadingT1
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas
open ComplexConjugate

/-- The ordered leading and complementary triples of a permutation of the six indices. -/
abbrev blockPerm (front back : Equiv.Perm I3) : Equiv.Perm I6 := Equiv.sumCongr front back

private abbrev Coordinate := (Fin 4 → ℝ) →ₗ[ℝ] ℝ

private def seedEntry : Matrix I3 I3 Coordinate :=
  !![0, 0, 0; 0, LinearMap.proj 0, LinearMap.proj 1; 0, LinearMap.proj 2, LinearMap.proj 3]

/-- A real lift of the four ordered source angles. Only its upper-left block is used. -/
def seedPhases (θ : Fin 4 → ℝ) : RMat6 :=
  Matrix.fromBlocks (Matrix.of fun a b => seedEntry a b θ) 0 0 0

/-- The four signed cross differences for the ordered leading corner, in release order. -/
def angles (k : Fin 4) (rf cf : Equiv.Perm I3) (θ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  cornerTheta (gphase k (seedPhases θ))
    (blockPerm rf (Equiv.refl _)) (blockPerm cf (Equiv.refl _))

private def angleLinear (k : Fin 4) (rf cf : Equiv.Perm I3) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  let entry (i j : I3) : Coordinate :=
    ![seedEntry (rf i) (cf j), -seedEntry (rf i) (cf j),
      seedEntry (cf j) (rf i), -seedEntry (cf j) (rf i)] k
  let delta (i j : I3) := entry i j - entry i 0 - entry 0 j + entry 0 0
  LinearMap.pi ![delta 1 1, delta 1 2, delta 2 1, delta 2 2]

private theorem angleLinear_apply (k : Fin 4) (rf cf : Equiv.Perm I3) (θ : Fin 4 → ℝ) :
    angleLinear k rf cf θ = angles k rf cf θ := by
  funext i
  fin_cases i <;> fin_cases k <;> rfl

/-- Sixteen scalar comparisons with the published rational corner map suffice for all angles. -/
theorem angles_eq_mulVec (k : Fin 4) (rf cf : Equiv.Perm I3) (B : Matrix (Fin 4) (Fin 4) ℚ)
    (entries : ∀ i j, (B i j : ℝ) = angles k rf cf (Pi.single j 1) i) (θ : Fin 4 → ℝ) :
    angles k rf cf θ = B.map (fun q => (q : ℝ)) *ᵥ θ := by
  have coefficients : B.map (fun q => (q : ℝ)) = LinearMap.toMatrix' (angleLinear k rf cf) := by
    apply Matrix.ext
    intro i j
    simpa only [Matrix.map_apply, LinearMap.toMatrix'_apply, angleLinear_apply] using entries i j
  rw [coefficients, LinearMap.toMatrix'_mulVec, angleLinear_apply]

/-- Conjugation negates the imaginary part. Transposition exchanges opposite-sign sides. -/
def orientation (k : Fin 4) (o : ℤˣ) : ℤˣ := ![o, -o, -o, o] k

private theorem leading_seedPhases (θ : Fin 4 → ℝ) :
    leadingBlock (phaseMat (seedPhases θ)) = seedCorner (seedOf θ) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [leadingBlock, phaseMat, seedPhases, seedEntry, Matrix.fromBlocks, seedCorner,
      Hadamard6.corner, seedOf, Circle.coe_exp]

private theorem gamma_leading_congr (k : Fin 4) {H K : Mat6}
    (h : leadingBlock H = leadingBlock K) :
    leadingBlock (gfun k H) = leadingBlock (gfun k K) := by
  have entry (a b : I3) : H (.inl a) (.inl b) = K (.inl a) (.inl b) :=
    congrFun (congrFun h a) b
  apply Matrix.ext
  intro a b
  fin_cases k
  · exact entry a b
  · exact congrArg (starRingEnd ℂ) (entry a b)
  · exact entry b a
  · exact congrArg (starRingEnd ℂ) (entry b a)

/-- Dephasing at a leading corner uses only its original nine entries. -/
private theorem leading_congr (k : Fin 4) (rf rb cf cb : Equiv.Perm I3)
    {H K : Mat6} (h : leadingBlock H = leadingBlock K) :
    leadingBlock (cornerMat k (blockPerm rf rb) (blockPerm cf cb) H) =
      leadingBlock (cornerMat k (blockPerm rf rb) (blockPerm cf cb) K) := by
  let redephase (B : Mat3) : Mat3 := fun i j =>
    star (B (rf i) (cf 0)) * B (rf i) (cf j) *
      (star (B (rf 0) (cf j)) * B (rf 0) (cf 0))
  exact congrArg redephase (gamma_leading_congr k h)

private theorem psi_perm (B : Mat3) (r c : Equiv.Perm I3) :
    psi (B.submatrix r c) = psi B := by
  simp only [psi_eq, sideSignature_submatrix]

private theorem psi_trans (B : Mat3) : psi Bᵀ = psi B := by
  simp only [psi_eq, sideSignature_transpose]

private theorem psi_conj (B : Mat3) : psi (B.map conj) = conj (psi B) := by
  simp only [psi_eq, sideSignature_map_conj, map_neg]

private def Signs (o : ℤˣ) (H : Mat6) : Prop :=
  0 < osgn o * (psi (rightBlock H)).im ∧ 0 < -osgn o * (psi (lowerBlock H)).im

private theorem signs_conj {o : ℤˣ} {H : Mat6} (h : Signs o H) : Signs (-o) (conjM H) := by
  change 0 < osgn (-o) * (psi ((rightBlock H).map conj)).im ∧
    0 < -osgn (-o) * (psi ((lowerBlock H).map conj)).im
  simpa only [Signs, osgn_neg, psi_conj, Complex.conj_im, neg_mul, mul_neg, neg_neg] using h

private theorem signs_trans {o : ℤˣ} {H : Mat6} (h : Signs o H) : Signs (-o) Hᵀ := by
  change 0 < osgn (-o) * (psi ((lowerBlock H)ᵀ)).im ∧
    0 < -osgn (-o) * (psi ((rightBlock H)ᵀ)).im
  simpa only [osgn_neg, psi_trans, neg_neg] using And.intro h.2 h.1

private theorem signs_gamma (k : Fin 4) {o : ℤˣ} {H : Mat6} (h : Signs o H) :
    Signs (orientation k o) (gfun k H) := by
  fin_cases k
  · exact h
  · exact signs_conj h
  · exact signs_trans h
  · change Signs o (conjM Hᵀ)
    simpa only [neg_neg] using signs_conj (signs_trans h)

/-- The angular cell and winding premises are purely real affine geometry in four variables. -/
theorem cornerIn_of_matched (target : Mixed.SeedBallCert) (k : Fin 4)
    (rf rb cf cb : Equiv.Perm I3) {θ : Fin 4 → ℝ} {o : ℤˣ} {H : Mat6}
    (hH : Hadamard6.IsHadamard H) (hp : 0 < seedR (seedOf θ)) (hm : MatchedO o (seedOf θ) H)
    (ho : target.o = orientation k o) {u : Fin 4 → ℝ} (hu : wnorm u < target.r)
    (N : Fin 4 → ℤ) (hθ : target.θ u = angles k rf cf θ + (2 * Real.pi) • fun i => (N i : ℝ)) :
    Mixed.CornerIn target k (blockPerm rf rb) (blockPerm cf cb) H := by
  have raw := leading_congr k rf rb cf cb (hm.2.1.trans (leading_seedPhases θ).symm)
  have side := signs_gamma k (o := o) (H := H) (signs_of_matchedO hp hm)
  have right : psi (rightBlock (cornerMat k (blockPerm rf rb) (blockPerm cf cb) H)) =
      psi (rightBlock (gfun k H)) :=
    (Mixed.psi_rightBlock_cornerMat k _ _ hH).trans (psi_perm (rightBlock (gfun k H)) rf cb)
  have lower : psi (lowerBlock (cornerMat k (blockPerm rf rb) (blockPerm cf cb) H)) =
      psi (lowerBlock (gfun k H)) :=
    (Mixed.psi_lowerBlock_cornerMat k _ _ hH).trans (psi_perm (lowerBlock (gfun k H)) rb cf)
  refine ⟨⟨u, hu, ?_⟩, ?_, ?_⟩
  · rw [hθ, seedOf_add_winding]
    exact raw.trans (leadingBlock_cornerMat_phaseMat k (blockPerm rf rb) (blockPerm cf cb) (seedPhases θ))
  · rw [ho, right]
    exact side.1
  · rw [ho, lower]
    exact side.2

/-- The T1 semantics quantify over representatives, so the matched witness inside any
source RepO can itself serve as the target's corner witness, with trivial row/column gauges. -/
theorem seedTarget_of_rep {σ ρ ε : Type} (S : σ → Mixed.SeedBallCert)
    (A : ρ → RecordCert) (E : ε → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (j l : σ) (k : Fin 4) (rf rb cf cb : Equiv.Perm I3) (w : Fin 4 → ℝ) {K : Mat6}
    (hp : 0 < seedR (seedOf ((S j).θ w))) (rep : RepO (S j).o (seedOf ((S j).θ w)) K)
    (ho : (S l).o = orientation k (S j).o) {u : Fin 4 → ℝ} (hu : wnorm u < (S l).r)
    (N : Fin 4 → ℤ) (hθ : (S l).θ u = angles k rf cf ((S j).θ w) + (2 * Real.pi) • fun i => (N i : ℝ)) :
    Mixed.EdgeX.SeedTargetEHolds S A E j (.seed (.t1 l k (blockPerm rf rb) (blockPerm cf cb))) w := by
  obtain ⟨H, hH, hm, _⟩ := rep
  exact ⟨H, RepO.of_matched hH hm, cornerIn_of_matched (S l) k rf rb cf cb hH hp hm ho hu N hθ⟩

/-- Install the ordered leading-corner transfer on an actual certified source ball. -/
theorem seedTarget_of_chart {σ ρ ε : Type} (S : σ → Mixed.SeedBallCert)
    (A : ρ → RecordCert) (E : ε → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (j l : σ) (k : Fin 4) (rf rb cf cb : Equiv.Perm I3) (w : Fin 4 → ℝ)
    (hw : wnorm w ≤ (S j).r) (ho : (S l).o = orientation k (S j).o)
    {u : Fin 4 → ℝ} (hu : wnorm u < (S l).r) (N : Fin 4 → ℤ)
    (hθ : (S l).θ u = angles k rf cf ((S j).θ w) + (2 * Real.pi) • fun i => (N i : ℝ)) :
    Mixed.EdgeX.SeedTargetEHolds S A E j (.seed (.t1 l k (blockPerm rf rb) (blockPerm cf cb))) w := by
  obtain ⟨hp, Q, _, rep, _⟩ := (S j).hC1 w hw
  exact seedTarget_of_rep S A E j l k rf rb cf cb w hp rep ho hu N hθ

run_cmd do
  for decl in [``angles_eq_mulVec, ``cornerIn_of_matched, ``seedTarget_of_rep, ``seedTarget_of_chart] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.LeadingT1
