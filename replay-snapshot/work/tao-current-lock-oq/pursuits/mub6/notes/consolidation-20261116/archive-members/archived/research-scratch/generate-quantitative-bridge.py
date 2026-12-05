"""Connect the proposed quantitative replay to the original physical polynomials."""
from pathlib import Path
import re
R=Path('/home/timidly/qatlas-workspaces/pursue-581')
W=Path('/home/timidly/.qatlas-lean-lib/tmp/pursue-mub6-581-local')
s=(R/'QuantumAlgorithm/Papers/OnTheImpossibilityToExtendTriplesOfMutuallyUnbiasedProductBasesInDimensionSix2012/CanonicalCertificate.lean').read_text()
inputs={int(i):e for i,e in re.findall(r'^    \(h(\d+) : (.*) = 0\)$',s,re.M)}
a=[(W/'QuantitativeBridgePrelude.lean').read_text()]
for i in range(2,6): a.append(f'  · exact hn {i}\n')
for i in range(1,6): a.append(f'  · simpa only [Complex.norm_conj] using hn {i}\n')
for i in range(1,6): a.append(f'  · exact he {i}\n')
for n in range(5,15):
    M='H' if n<10 else 'K'; j=(n-5)%5
    e=inputs[n]
    e=re.sub(r'\br\b','(Real.sqrt 3 : ℂ)',e)
    for i in range(1,6):
        e=re.sub(r'\bx'+str(i)+r'\b',f'(z {i})',e)
        e=re.sub(r'\by'+str(i)+r'\b',f'((starRingEnd ℂ) (z {i}))',e)
    raw=f'Inner (fun i => {M} i {j}) z'
    a.append(f'  · have heq : ({e} : ℂ) =\n        {raw} * (starRingEnd ℂ) ({raw}) - 6 := by\n')
    simp='inner_apply, '+M+', omega_formula, omegaBar_formula, Fin.sum_univ_succ, hz0'
    if M=='K' or j in [1,2,4]: simp+=', map_ofNat'
    a.append('      simp ['+simp+']\n')
    if M=='K': a.append('      ring_nf\n      norm_num [Complex.I_sq]\n')
    elif j in [1,2,4]: a.append('      norm_num\n')
    a.append('      ring\n    rw [heq]\n    exact '+('hh' if M=='H' else 'hk')+f' {j}\n')
a.append('\nend QuantumAlgorithm.Papers.McNultyWeigert2012.Quantitative\n#print axioms QuantumAlgorithm.Papers.McNultyWeigert2012.Quantitative.flat_residual_barrier\n')
(W/'CanonicalQuantitativeBridgeProbe.lean').write_text(''.join(a))
