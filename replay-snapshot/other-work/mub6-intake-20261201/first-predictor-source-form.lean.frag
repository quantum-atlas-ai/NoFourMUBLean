/-- The 36 flattened velocities have precisely the published first row differences. -/
theorem source_speed (A : Matrix Cell (Fin 4) ℝ) (p : Parameters) :
    PhysicalNormalMap.velocity (PublishedProjection.rawSlopes (FirstHessian.columnPhases A))
      (fun j => p j) = differences (A *ᵥ (fun j => p j)) := by
  funext i k
  simp only [PhysicalNormalMap.velocity,PublishedProjection.rawSlopes,PublishedProjection.rowDiff,
    FirstHessian.columnPhases,differences,mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]

/-- The acceleration uses every ordered pair and the same frozen normal frame as the published chart. -/
theorem source_acceleration (Z : HessianTensorTransport.Coeffs) (p : Parameters) :
    PhysicalNormalMap.acceleration
      (PublishedProjection.rawCurvatures (SourceChartCoordinates.quadraticColumn
        (HessianTensorTransport.coefficients Z))) (fun j => p j) =
        differences ((frame*Z) *ᵥ (fun j => dyad p j)) := by
  let F := SourceChartCoordinates.quadraticColumn (HessianTensorTransport.coefficients Z)
  have q (i k : Fin 6) : MatchedPhaseError.quadratic F p i k =
      ((frame*Z) *ᵥ (fun j => dyad p j)) (i,k) := by
    rw [show F = _ from rfl,HessianTensorTransport.action,← Matrix.mulVec_mulVec]
    simp only [NormalBasis.normalCombination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      mulVec,dotProduct,frame]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  funext i k
  calc
    _ = PublishedProjection.rowDiff (MatchedPhaseError.quadratic F p) i k := by
      change PhysicalNormalMap.acceleration (PublishedProjection.rawCurvatures F) _ _ _ = _
      simp only [PhysicalNormalMap.acceleration,PublishedProjection.rawCurvatures,PublishedProjection.rowDiff,
        MatchedPhaseError.quadratic,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
        sub_mul,Finset.sum_sub_distrib,mul_comm,mul_left_comm,mul_assoc]
    _ = _ := by rw [PublishedProjection.rowDiff,differences,q,q]

theorem lineJet_in_source_coordinates (h v : Space) (p : Parameters) (n : Fin 6) (t : ℝ) :
    lineJet h v p n t =
      projected (canonicalLeft (normalJac (actualH h v))) (gramWeights (actualH h v))
        (PhysicalNormalMap.velocity
          (PublishedProjection.rawSlopes (FirstHessian.columnPhases (tangent (actualH h v)))) (fun j => p j))
        (PhysicalNormalMap.acceleration (PublishedProjection.rawCurvatures
          (SourceChartCoordinates.quadraticColumn (HessianTensorTransport.coefficients (trueNormalTensor h v))))
          (fun j => p j)) n t := by
  rw [source_speed,source_acceleration]
  rfl

