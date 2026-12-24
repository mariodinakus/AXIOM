# Sprint 11 · 24 December 2026

Run `python3 scripts/check_sprint11.py` from the root. All 102 IDs were distinct and had evidence and next steps. This is a structural check only. No baseline score changes. The arguments below are independent derivations of special cases, with no novelty claim. [Four draft lemmas](Sprint11.lean) await `lake env lean research/Sprint11.lean` and an axiom audit. They are outside the default build.

## Quantum information

**SIC in dimension 3.** For a primitive cube root w, take the three cyclic shifts of (0,1,−w^k)/√2 for k=0,1,2. Different zero positions leave one overlapping coordinate, giving squared overlap 1/4. Equal zero positions give |1+w|²/4 or its conjugate counterpart, also 1/4. Each projector is positive because its quadratic form is a squared modulus. Each diagonal entry of their sum is 6/2=3 and off-diagonal entries cancel by 1+w+w²=0. Dividing the projectors by three gives a POVM. The script checks all 36 pairs in exact Eisenstein arithmetic.

**Four-party AME.** Give amplitude 1/d to each word (i,j,i+j,i+2j) modulo d, zero elsewhere. The six two-column determinants are 1,1,2,−1,−1,1. For every odd d≥3 they are units, even for composite d. Each pair of coordinates determines the input uniquely. Across any balanced cut the coefficient matrix is a permutation matrix divided by d, giving reduced state I/d². For even d, (i,i+2j) has only d²/2 outputs since j and j+d/2 coincide there. This rules out this construction alone. All six counts checked for d=2 through 101. A separate construction over a field with four elements could replace 2 by an element distinct from 0 and 1.

## Models

**E05.** For real coefficients the recurrence x(t+1)=a x(t)−b x(t−1) decays for every initial pair iff |b|<1 and |a|<1+b. The roots have product b. Necessity follows by evaluating the monic polynomial at ±1, both positive for roots inside the disk. Conversely conjugate roots have squared modulus b. For real roots, positivity at both endpoints excludes straddling either endpoint or equality, and |b|<1 excludes both lying beyond the same endpoint. Repeated interior roots still decay. Tested on 6,561 pairs in tenths from −4 to 4.

**B05.** For state update A and scalar observation C=(u,v), set CA=(p,q). The first two readings identify the initial state iff uq−vp≠0 by inversion. Otherwise (−v,u) is invisible for nonzero C, and every vector is invisible for zero C. Cayley–Hamilton expresses all subsequent rows as linear combinations of the first two. Tested on 15,625 integer systems.

**M05.** With transition probabilities p from state 1 to 2 and q in reverse, stationary first-state mass solves xp=(1−x)q. It is q/(p+q) unless both vanish, when every distribution works. Uniqueness does not guarantee convergence. At p=q=1 the chain alternates. Checked 10,201 hundredth-grid laws. Abstract probability only.

## Further deductions for the next formalization

- **Lonely Runner.** For a fixed runner, if all nonzero relative integer speeds have the same 2-adic valuation k and there are no ties, time 1/2^(k+1) puts every rival at half a lap. This handles arbitrarily many rivals for that runner. It gives no guarantee for runners failing the hypothesis.
- **Arrow.** Uniform initial mass on {0,1} under the four-cycle 0→1→2→3→0, with coarse cells {0,1} and {2,3}, gives coarse Shannon entropy 0,1,0,1 bits. Initial growth coexists with exact recurrence.
- **Dim3.** Requiring three independent spatial directions directly would assume the desired lower bound. The restoring test still admits two dimensions.
- **E06/E07.** If the Lipschitz constants of successive maps have product r<1 in every block of length m, distances after km steps are at most r^k times the initial distance by composition. For a coordinatewise capped affine map the sup-norm constant is bounded by the maximum absolute row sum since clipping is nonexpansive.
- **B03/B08.** A symmetric nearest-neighbor walk absorbed at 0,N has upper exit probability i/N and mean duration i(N−i). Substitution gives the harmonic and Poisson recurrences with the prescribed boundaries. Uniqueness follows since a homogeneous difference with zero endpoints is affine and zero. Finite expectation follows from probability at least 2^(−N) of absorption per N-step block.
- **M08.** For prevalence t, sensitivity s and false-positive rate f with positive denominator, predictive value ≥c iff (1−c)ts−c(1−t)f≥0. For fixed t and a polygon of feasible (s,f), checking vertices suffices by affinity. If t also varies jointly this shortcut can fail. On the segment from (t,s,f)=(1/5,1/5,1/100) to (4/5,4/5,1), both endpoints pass c=1/2 but the midpoint fails since 1/4<101/400. No clinical inference.

The 20 Erdős and 50 OEIS entries received registry checks only. The remaining targets retain their previous evidence. No general open problem is claimed solved.
