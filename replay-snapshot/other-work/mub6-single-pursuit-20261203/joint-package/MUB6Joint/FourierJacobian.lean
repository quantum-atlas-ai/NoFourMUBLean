import QatlibOpenQuestions.OpenQuestions.MUB6.FourierJacobianForm
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierNormalDirections
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierAnchorOrigin
import NoFourMUBs.SeedAtlas.XShape
import NoFourMUBs.NormalBound
import Lean.Util.CollectAxioms

/-! The sharp normal singular-value bound for the original phase Jacobian at the Fourier chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
namespace MUB6Joint.FourierJacobian
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open Qatlib.MUB.FourierAnchorOrigin QatlibOpenQuestions.MUB6.FourierNormalSpectrum
open scoped BigOperators

private abbrev ix : I6 ≃ Fin 6 := finSumFinEquiv

private def root (i j : Fin 6) : CycloSix := QuadraticAlgebra.omega ^ powers i j
private def ratPhase (r : Index) (j : Fin 6) : CycloSix := root r.1 j * star (root r.2 j)

private theorem trig_table : ∀ a b j : Fin 6,
    2*(ratPhase (a,b) j).re+(ratPhase (a,b) j).im = cosine (residue (a,b) j) ∧
      (ratPhase (a,b) j).im = sine (residue (a,b) j) := by decide +kernel

private theorem embed_value (z : CycloSix) : embed z = (z.re:ℂ)+(z.im:ℂ)*zeta := by
  change z.re • (1:ℂ) + z.im • zeta = _
  simp [zsmul_eq_mul]

private theorem embed_conj (z : CycloSix) : embed (star z) = star (embed z) := by
  have hz : star zeta = 1-zeta := by
    apply Complex.ext <;> simp [zeta]
    ring
  rw [embed_value,embed_value,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]
  simp [hz,star_mul']
  ring

private theorem original_entry (a j : I6) :
    phaseMat F6phase a j = embed (root (ix a) (ix j)) := by
  have ind (i : I6) : xidx i = (ix i).val := by cases i <;> rfl
  have phase : F6phase a j = q0 (ix a) (ix j) := by
    simp only [F6phase,Matrix.of_apply,q0,powers,ind]
    ring
  change Complex.exp ((F6phase a j:ℂ)*Complex.I) = _
  rw [phase,exp_q0]
  rfl

private theorem coefficients (r : Index) (j : Fin 6) :
    2*embed (ratPhase r j) = (cosine (residue r j):ℂ) +
      ((Real.sqrt 3:ℂ)*(sine (residue r j):ℂ))*Complex.I := by
  obtain ⟨hc,hs⟩ := trig_table r.1 r.2 j
  change 2*(ratPhase r j).re+(ratPhase r j).im = cosine (residue r j) at hc
  change (ratPhase r j).im = sine (residue r j) at hs
  rw [← hc,← hs,embed_value]
  apply Complex.ext <;> simp [zeta,Complex.mul_re,Complex.mul_im] <;> ring

private theorem dot_difference (h : Fin 6 → ℤ) (v : Index → ℝ) (r : Index) :
    (∑ p : Index, ((incidence r p.1 * h p.2:ℤ):ℝ)*v p) =
      ∑ j : Fin 6, (h j:ℝ)*(v (r.1,j)-v (r.2,j)) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have fixed (i : Fin 6) : ((incidence r i*h j:ℤ):ℝ)*v (i,j) =
      (if i=r.1 then (h j:ℝ)*v (r.1,j) else 0) -
      (if i=r.2 then (h j:ℝ)*v (r.2,j) else 0) := by
    by_cases a : i=r.1 <;> by_cases b : i=r.2 <;>
      simp [incidence,a,b,eq_comm] <;> grind
  simp_rw [fixed]
  simp [Finset.sum_sub_distrib,mul_sub]

private noncomputable def vector (ν : RMat6) (p : Index) : ℝ := ν (ix.symm p.1) (ix.symm p.2)

private noncomputable def rowValue (v : Index → ℝ) (r : Index) : ℂ :=
  ∑ j, embed (ratPhase r j)*((v (r.1,j)-v (r.2,j):ℝ):ℂ)

private theorem scaled_row (v : Index → ℝ) (r : Index) :
    2*rowValue v r = (dotRow cosineRow v r:ℂ) +
      ((Real.sqrt 3:ℂ)*(dotRow sineRow v r:ℂ))*Complex.I := by
  have c := dot_difference (fun j => cosine (residue r j)) v r
  have s := dot_difference (fun j => sine (residue r j)) v r
  change dotRow cosineRow v r = _ at c
  change dotRow sineRow v r = _ at s
  rw [c,s,rowValue,Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,coefficients]
  ring

private theorem original_jac (ν : RMat6) (a b : I6) :
    Jac F6phase ν a b = rowValue (vector ν) (ix a,ix b)*Complex.I := by
  change (∑ j, phaseMat F6phase a j * star (phaseMat F6phase b j) *
    (((ν a j-ν b j:ℝ):ℂ)*Complex.I)) = _
  have h (j : I6) : phaseMat F6phase a j * star (phaseMat F6phase b j) =
      embed (ratPhase (ix a,ix b) (ix j)) := by
    simp only [original_entry,ratPhase,map_mul,embed_conj]
  simp_rw [h,← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  let f := fun j : Fin 6 => embed (ratPhase (ix a,ix b) j)*
    ((vector ν (ix a,j)-vector ν (ix b,j):ℝ):ℂ)
  change _ = ∑ j, f j
  rw [← Equiv.sum_comp ix f]
  simp [f,vector]

private theorem size_row (v : Index → ℝ) (r : Index) :
    4*‖rowValue v r‖^2 = (dotRow cosineRow v r)^2 + 3*(dotRow sineRow v r)^2 := by
  have h := congrArg (fun z : ℂ => ‖z‖^2) (scaled_row v r)
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp only [norm_mul] at h
  rw [Complex.sq_norm] at h
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at h
  nlinarith [sq]

/-- A horizontal integer frame for the four Fourier parameters. -/
noncomputable def frame (k : Fin 4) : RMat6 := Matrix.of fun a j => (mode (tangent k) (ix a,ix j):ℝ)

/-- On its horizontal normal complement the published Fourier Jacobian is bounded below by √3. -/
theorem gap (ν : RMat6) (hor : IsHorizontal ν)
    (orth : ∀ k, ∑ a, ∑ j, frame k a j*ν a j = 0) :
    Real.sqrt 3 * frob ν ≤ outNorm (Jac F6phase ν) := by
  let v := vector ν
  have row (a : Fin 6) : ∑ j, v (a,j) = 0 := by
    change ∑ j, ν (ix.symm a) (ix.symm j) = 0
    rw [Equiv.sum_comp ix.symm]
    exact hor.1 _
  have col (j : Fin 6) : ∑ a, v (a,j) = 0 := by
    change ∑ a, ν (ix.symm a) (ix.symm j) = 0
    rw [Equiv.sum_comp ix.symm]
    exact hor.2 _
  have ortho (k : Fin 4) : ∑ p, (mode (tangent k) p:ℝ)*v p = 0 := by
    rw [Fintype.sum_prod_type]
    let f := fun a j : Fin 6 => (mode (tangent k) (a,j):ℝ)*v (a,j)
    have h := orth k
    change ∑ a, ∑ j, f (ix a) (ix j) = 0 at h
    simp only [Equiv.sum_comp ix] at h
    exact h
  have fro : (frob ν)^2 = ∑ p, (v p)^2 := by
    rw [frob_eq_sqrt,Real.sq_sqrt (sumsq_nonneg _),Fintype.sum_prod_type]
    let f := fun a j : Fin 6 => (v (a,j))^2
    change (∑ a, ∑ j, f (ix a) (ix j)) = _
    simp only [Equiv.sum_comp ix]
  have out : (outNorm (Jac F6phase ν))^2 = (∑ r, ‖rowValue v r‖^2)/2 := by
    rw [outNorm_sq,Fintype.sum_prod_type]
    simp only [original_jac,norm_mul,Complex.norm_I,mul_one]
    let f := fun a b : Fin 6 => ‖rowValue v (a,b)‖^2
    change (∑ a, ∑ b, f (ix a) (ix b))/2 = _
    simp only [Equiv.sum_comp ix]
  have q := quadratic v
  simp_rw [← size_row] at q
  rw [← Finset.mul_sum] at q
  have lb := horizontal_gap v row col ortho
  have sq : (Real.sqrt 3*frob ν)^2 ≤ (outNorm (Jac F6phase ν))^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),fro,out]
    linarith
  exact le_of_sq_le_sq sq (outNorm_nonneg _)

#print axioms gap
run_cmd do
  for ax in ← Lean.collectAxioms ``gap do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FourierJacobian
