import MUB6Joint.FourierEdgeOpen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

/-! The derivative of an actual Hadamard chart satisfies the Gram kernel equation. -/
namespace MUB6Joint.FourierEdgeGramDeriv
open Filter Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas

private def entryL (a b : I6) : RMat6 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I6 => ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I6 => I6 → ℝ) a)

private theorem phase_product (P : RMat6) (a b c : I6) :
    Complex.exp (((P a c - P b c : ℝ) : ℂ) * Complex.I) =
      phaseMat P a c * star (phaseMat P b c) := by
  simp only [phaseMat, Matrix.of_apply, star_exp_mul_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The derivative of the actual row Gram entries agrees with the released phase Jacobian. -/
theorem gram_ray {Y : ℝ → RMat6} {D : RMat6} {s : ℝ}
    (velocity : ∀ a b, HasDerivAt (fun t => Y t a b) (D a b) s) (a b : I6) :
    HasDerivAt (fun t => (phaseMat (Y t) * (phaseMat (Y t))ᴴ) a b) (Jac (Y s) D a b) s := by
  have entry (c : I6) :
      HasDerivAt (fun t => Complex.exp (((Y t a c - Y t b c : ℝ) : ℂ) * Complex.I))
        (Complex.exp (((Y s a c - Y s b c : ℝ) : ℂ) * Complex.I) *
          (((D a c - D b c : ℝ) : ℂ) * Complex.I)) s :=
    ((((velocity a c).sub (velocity b c)).ofReal_comp).mul_const Complex.I).cexp
  have sum := HasDerivAt.fun_sum (fun (c : I6) (_ : c ∈ Finset.univ) => entry c)
  simpa only [phase_product, Matrix.mul_apply, conjTranspose_apply, Jac, Matrix.of_apply] using sum

/-- The derivative of a differentiable phase graph is in the physical Gram
kernel whenever its matrices are Hadamard in a neighbourhood. -/
theorem chart_kernel {P : RMat6} {δ : (Fin 4 → ℝ) → RMat6} {w : Fin 4 → ℝ}
    {A : (Fin 4 → ℝ) →L[ℝ] RMat6}
    (derivative : HasStrictFDerivAt δ A w)
    (hadamard : ∀ᶠ x in 𝓝 w, Hadamard6.IsHadamard (phaseMat (P + δ x)))
    (u : Fin 4 → ℝ) : Jac (P + δ w) (A u) = 0 := by
  let ray (s : ℝ) := w + s • u
  have initial : ray 0 = w := by simp [ray]
  have drive : HasDerivAt ray u 0 := by
    simpa only [ray, id_eq, one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w)
  have along : HasDerivAt (fun s => δ (ray s)) (A u) 0 :=
    derivative.hasFDerivAt.comp_hasDerivAt_of_eq drive initial.symm
  have shift : HasDerivAt (fun s => P + δ (ray s)) (A u) 0 := along.const_add P
  have eval (a b : I6) : HasDerivAt (fun s => (P + δ (ray s)) a b) ((A u) a b) 0 :=
    (entryL a b).hasFDerivAt.comp_hasDerivAt shift
  have to_w : Tendsto ray (𝓝 0) (𝓝 w) := by simpa only [initial] using drive.continuousAt
  have nearby := to_w.eventually hadamard
  ext a b
  have line := gram_ray eval a b
  let c : ℂ := ((6 : ℂ) • (1 : Mat6)) a b
  have flat : HasDerivAt (fun s => (phaseMat (P + δ (ray s)) *
      (phaseMat (P + δ (ray s)))ᴴ) a b) 0 0 := by
    apply (hasDerivAt_const 0 c).congr_of_eventuallyEq
    filter_upwards [nearby] with s h
    exact congrArg (fun M : Mat6 => M a b) h.2
  simpa only [initial, Matrix.zero_apply] using line.unique flat

/-- For an actual Hadamard chart the normal graph margin supplies openness from the injective
strict derivative of the horizontal phases. -/
theorem hopen_from_chart {P : RMat6} {V : Fin 4 → RMat6} {σ R r : ℝ}
    (η : RMat6 →L[ℝ] (Fin 4 → ℝ)) (δ : (Fin 4 → ℝ) → RMat6)
    (projects : ∀ ν, IsHorizontal ν → ∀ k, ∑ a, ∑ b, V k a b * (ν - tang V (η ν)) a b = 0)
    (gap : ∀ v, IsHorizontal v → (∀ k, ∑ a, ∑ b, V k a b * v a b = 0) →
      σ * frob v ≤ outNorm (Jac P v))
    (margin : 2 * Real.sqrt 3 * R < σ)
    (radius : ∀ w, wnorm w < r → frob (δ w) ≤ R)
    (hadamard : ∀ w, wnorm w < r → Hadamard6.IsHadamard (phaseMat (P + δ w)))
    (differentiates : ∀ w, wnorm w < r →
      ∃ A : (Fin 4 → ℝ) →L[ℝ] RMat6, HasStrictFDerivAt δ A w ∧
        Function.Injective A ∧ (∀ u, IsHorizontal (A u))) :
    ∀ w, wnorm w < r → (fun x => η (δ x)) '' {x | wnorm x < r} ∈ 𝓝 (η (δ w)) := by
  apply FourierEdgeOpen.hopen η δ projects gap margin radius
  intro w hw
  obtain ⟨A,deriv,inj,horizontal⟩ := differentiates w hw
  have nearby : ∀ᶠ x in 𝓝 w, Hadamard6.IsHadamard (phaseMat (P + δ x)) := by
    have ball : {x : Fin 4 → ℝ | wnorm x < r} ∈ 𝓝 w :=
      (isOpen_lt continuous_wnorm continuous_const).mem_nhds hw
    filter_upwards [ball] with x hx
    exact hadamard x hx
  exact ⟨A,deriv,inj,horizontal,chart_kernel deriv nearby⟩

#print axioms chart_kernel
#print axioms hopen_from_chart
run_cmd do
  for decl in #[``chart_kernel, ``hopen_from_chart] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.FourierEdgeGramDeriv
