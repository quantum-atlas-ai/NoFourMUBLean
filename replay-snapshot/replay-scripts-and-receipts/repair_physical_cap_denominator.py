from continue_proofs_dec03 import t,build
fs=[t/'PhysicalAffineCap.lean',t/'group00-source-t0/MUB6Joint/Mixed/PhysicalAffineCap.lean',t/'group00-geometry-qa/MUB6Joint/Mixed/PhysicalAffineCap.lean']
for f in fs:
 s=f.read_text().replace('    simp only [div_pow, ← Finset.sum_div, normsq, div_self (ne_of_gt (sq_pos_of_pos hr))]','    simp only [div_pow, div_eq_mul_inv, ← Finset.sum_mul, normsq, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne\')]')
 a=s.index('    simp only [← mul_div_assoc');b=s.index('  obtain ⟨u, hu',a)
 s=s[:a]+"""    have quotient : (∑ i : Fin 4, (a.normal i.castSucc : ℝ) * (w i / r)) =
        (∑ i : Fin 4, (a.normal i.castSucc : ℝ) * w i) / r := by
      simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
    rw [quotient, hsum, le_div_iff₀ hr]
    apply (mul_le_mul_iff_right₀ den).mp
    calc
      (c.den : ℝ) * (-(a.normal 4 : ℝ) * r) = (c.num : ℝ) * r := by rw [← hheight]; ring
      _ ≤ _ := hit
"""+s[b:]
 f.write_text(s)
build('pilot-physical-t0-v3',t/'group00-geometry-qa',['MUB6Joint.Mixed.Group00T0'])
