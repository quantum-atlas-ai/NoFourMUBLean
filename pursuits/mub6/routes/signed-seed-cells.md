# Signed-seed Stage A: a certified batch of rejected mixing cells

Unit: `S4-MUB6-STAGE-A`; local contract `603:G32`. This is a faithful
consumer of the existing OpenAI-style completion comparison, not a new
four-basis theorem or a claim of mathematical priority. It is problem-specific
and belongs in `QuantumAlgorithm/OpenQuestions/MUB6/`.

## Exact center and correlated entry test

Use `a=-1`, `b=c=(1,1,-1,-1)`. The center is realized by the existing
Fourier-table fixture; it is not an all-ones or nonunitary surrogate. Put
`r=√2/2`, and take the two kernel columns `(r,-r,0,0)` and `(0,0,r,-r)`.
The canonical inverse is `G=C/4`, with operator norm exactly `1/2`.
`SignedSeedFrames` proves all kernel, Gram, inverse and range certificates.
No numerical inverse or unspecified choice of frame is supplied as a premise.

For the exact comparison `D(U)=-C E† G†+√6 K U K†`, first-row entries form
pairs `-1/2 ± (√6/2)u`, for `u=U00` and `u=U01`. Hence

`|D0,2j|²+|D0,2j+1|² = 1/2+3|U0j|²`.

If a true flat block lies within Frobenius distance `1/8` of `D(U)`, each
paired modulus is at least `7/8`, forcing both `|U00|²,|U01|²≥11/32`.
For the existing radian U(2) parametrization these are `cos(t)²,sin(t)²`.
Thus the entire closed slabs `|t|≤7/12` and `|π/2-t|≤7/12` are impossible,
with the other three angles arbitrary. The strict numerical gap is
`11/32-(7/12)²=1/288`; the check never drops an equality boundary.

## Whole-source coverage, rather than an assumed comparison distance

Take the closed nine-phase seed ball `Σs_k²≤(1/32)²` and `N=256`.
The exact existing `completion_phase_cell_z_bound` is instantiated with the
explicit frames and `mB=mC=2`, deriving the polar and all four finite indices.
For every actual H satisfying both Gram identities, all entry norm squares 1,
and the three shared-phase block identities, the generated distance is `<1/8`.
The rational budget proof uses `A*≤2`, `q≤7/2048`, `p≤1/512`,
`Rs(√6+A*)/2≤5/64`, and `6π/256+p≤49/512`. The sum of squares is at most
`4001/262144 < 4096/262144=(1/8)²`; no floating approximation is used.

The mixing midpoint is `(2jt+1)π/256`, with `jt:Fin64`. The elementary bound
`π<3.15` certifies that `jt≤23` or `jt≥40` lies in the rejected slabs.
`rejectMixing` is executable; its list has 48 indices. Every true source
completion is covered by a surviving index `24≤jt≤39`, with the comparison
distance and the same four indices retained together.

This removes 48 of this seed's 64 mixing bins, simultaneously for all
128×256×256 other angle indices. It is **not** a global volume fraction,
a measured speedup, or a claim that 75% of the MUB problem is completed.
The source is genuinely feasible, so the surviving 16 bins are essential.
The certificate handles the whole closed source ball, not only its center.

## Limitations and the next falsifiable comparison

The explicit sign symmetry is used in the cancellation identity; arbitrary
center frames do not inherit it. Generalize with certified defect terms or
center-specific weighted identities, then compare rejected cells and cost on
the same actual source inputs. A larger list of theorems is not that comparison.

The regression also transports the existing Fourier-table Hadamard by the
unitary mixing of rows 2 and 4 with coefficients `(1+z)/2,(1-z)/2`, `|z|=1`.
The two rows have equal entries in columns 0,2,3 and opposite entries in
columns 1,4,5; therefore the operation multiplies only the latter entries by z.
Both Gram equations and every entry's modulus are proved exactly. At
`z=exp(i/64)` the source is genuinely different from the center and its
shared displacement has `s5=s7=1/64`, all other coordinates zero, with energy
`1/2048 < 1/1024`. The final surviving-cell consumer retains this input.
This verifies nonvacuous preservation of a displaced source; it is a test of
the new filter, not a newly discovered Hadamard or three-basis construction.
