import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.BasisModel

set_option autoImplicit false

namespace QuantumAlgorithm.OpenQuestions.MUB6

/-- The columns of the actual basis `b`, expressed in the common complete basis `a`. -/
noncomputable def basisCoordinateMatrix {d : ℕ}
    (a b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) :
    Matrix (Fin d) (Fin d) ℂ :=
  a.toBasis.toMatrix b

end QuantumAlgorithm.OpenQuestions.MUB6
