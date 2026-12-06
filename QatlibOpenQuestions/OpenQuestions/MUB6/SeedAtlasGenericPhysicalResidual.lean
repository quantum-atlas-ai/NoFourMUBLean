module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericPhysicalRay
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericRayResidual
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric Set

namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericPhysicalRay
open NormalBasis (Cell frame)
open ExactCenterGram (H6 pack)
open FirstTangent (jac)
open FirstHessian (phaseOf)
open HessianTensorTransport (Coeffs dyad)
open PhysicalNormalMap (Parameters)
open GenericFirstPredictorJets (gramWeights projectedJet)
open ProjectedPredictor (Normal)

theorem full_ball_residual (m : H6) (W : Matrix (Fin 21) (Fin 30) ℝ)
    (A : Matrix Cell (Fin 4) ℝ) (Z : Coeffs)
    (gram : m*mᴴ=(6:ℂ) • 1)
    (h1 : ∀ p : Parameters, W*ᵥ(jac m*ᵥ(A*ᵥ(fun j=>p j)))=0)
    (h2 : ∀ p : Parameters,
      W*ᵥ(jac m*ᵥ((frame*Z)*ᵥ(fun j=>dyad p j))+
        pack (GramVariation.bilinear (fun i k => -gramWeights m i k)
          (phaseOf (A*ᵥ(fun j=>p j))) (phaseOf (A*ᵥ(fun j=>p j)))))=0)
    (r a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (third : ∀ p : Parameters, ‖p‖=1 → ‖lineJet m W A Z p 3 0‖≤a)
    (fourth : ∀ p : Parameters, ‖p‖=1 → ‖lineJet m W A Z p 4 0‖≤b)
    (fifth : ∀ p : Parameters, ‖p‖=1 → ∀ t∈Icc 0 r, ‖lineJet m W A Z p 5 t‖≤c) :
    ∀ p∈closedBall (0:Parameters) r, ‖F m W A Z (p,0)‖≤a*r^3/6+b*r^4/24+c*r^5/120 := by
  let f := lineJet m W A Z
  have zeroth (p : Parameters) : f p 0 0=0 :=
    GenericFirstPredictorJets.projected_constant_zero m W (A*ᵥ(fun j=>p j))
      ((frame*Z)*ᵥ(fun j=>dyad p j)) gram
  have first (p : Parameters) : f p 1 0=0 :=
    GenericFirstPredictorJets.projected_first_zero m W _ _ (h1 p)
  have second (p : Parameters) : f p 2 0=0 :=
    GenericFirstPredictorJets.projected_second_zero m W _ _ (h2 p)
  have radial (p : Parameters) (t : ℝ) : F m W A Z (t • p,0)=f p 0 t :=
    physical_ray m W A Z p t
  have zero : F m W A Z (0,0)=0 := by
    have e := radial 0 0
    rw [zero_smul] at e
    exact e.trans (zeroth 0)
  exact PredictorRemainder.fifth_order_uniform_closedBall (fun p=>F m W A Z (p,0)) f r a b c ha hb hc
    (fun p _ i t _ => line_deriv m W A Z p i t)
    (fun p _ => zeroth p) (fun p _ => first p) (fun p _ => second p)
    third fourth fifth (fun p _ t _ => radial p t) zero

#print axioms full_ball_residual
run_cmd do
  for ax in ← Lean.collectAxioms ``full_ball_residual do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericPhysicalRay
