# Sprint 11 — 15 December 2026

Status: mathematical arguments below are written proofs or reductions, not new kernel-certified results unless CI is explicitly confirmed. No claim of priority or complete solution to a general open problem. Sprint 10's 140 audited declarations remain the baseline.

## A335624: no obstruction modulo any fixed integer

**Theorem (written proof; formalization not complete).** For every nonnegative integer n and every positive integer M there exist nonnegative integers x,y,z,w,t with
x+3y+4z=t² exactly, and x²+y²+z²+w² ≡ n (mod M).

This applies even to the four exceptional families of Sprint 10; it is not a representation with squared sum exactly n. In particular a finite congruence sieve alone cannot distinguish the exceptional numbers from the represented numbers.

### Odd prime powers
Work first over F_p for odd prime p. Set t=0 and x=-3y-4z. The squared sum is the ternary quadratic form
Q(y,z,w)=10y²+24yz+17z²+w².
Its symmetric matrix has determinant 26. For p≠13 it is nondegenerate. Diagonalize by a change of basis over F_p to aX²+bY²+cZ² with abc≠0. The sets {aX²} and {-c-bY²} each have (p+1)/2 elements; they intersect. Taking Z=1 yields a nonzero isotropic vector u. For the associated bilinear form B, choose v with B(u,v)≠0. Replacing v by v-Q(v)/(2B(u,v))·u makes v isotropic without changing B(u,v). Thus for every residue N, Q(u + N/(2B(u,v))·v)=N. This point is smooth: its pairing with v is B(u,v)≠0, so some partial derivative is nonzero.
For p=13 set z=0. Q=w²+10y²=(w-4y)(w+4y) modulo 13. Choose the factors to be 1 and N, which is possible since 8 is invertible. This is a smooth point, including N=0, because one factor equals 1.
For every prime power p^k, lift the smooth solution one digit at a time: if Q(a)≡n modulo p^j, replace a chosen coordinate a_i by a_i+c p^j; modulo p^{j+1} the change is c p^j ∂_iQ(a), and the derivative remains a unit. Choose c to match the next digit. Recover x modulo p^k from the linear relation. This proves local solubility for all odd prime powers.

### Powers of two
For c∈{1,2} set x=c t²-3y-4z and F_c=x²+y²+z²+w².
Half of the three partial derivatives in y,z,w are y-3x, z-4x, w. The following base certificates list (x,y,z,w,t) modulo 8, with squared sum n modulo 8, linear form c t² modulo 8, and at least one of these half-derivatives odd.

| n mod 8 | c=1 | c=2 |
|---|---|---|
|1|(1,0,0,0,1)|(0,0,0,1,0)|
|2|(1,0,0,1,1)|(4,0,1,1,0)|
|3|(5,0,1,1,1)|(5,1,0,1,0)|
|4|(1,1,1,1,0)|(1,1,1,1,0)|
|5|(1,0,0,2,1)|(2,0,0,1,1)|
|6|(5,0,1,2,1)|(6,0,1,1,1)|
|7|(2,1,1,1,1)|(1,1,1,2,0)|

Choose integer representatives with x defined by the exact linear equation, possibly negative. If F_c≡n modulo 2^j with j≥3, changing the selected y,z or w by 2^{j-1} changes F_c modulo 2^{j+1} by 2^j times an odd integer. The quadratic remainder is divisible by 2^{2j-2}, hence by 2^{j+1}. The parity of the selected half-derivative is unchanged. Choose whether to make the change, obtaining a solution at each higher power. Thus both auxiliary equations are soluble modulo arbitrary powers of two whenever n is not divisible by 8.
If n=0 choose the zero tuple. Otherwise remove factors of 16 from n, writing n=16^a m with 16∤m. If 8∤m use c=1. If 8|m, then m/4 has valuation exactly one, so use c=2 at m/4. Double its four coordinates and its root: the norm becomes m and the linear form becomes a square modulo the desired power. Finally scale all four coordinates by 4^a and the square root by 2^a. This constructs a solution modulo any 2^k (a higher precision than required is harmless).

### Combining local solutions
Chinese remainder theorem combines all five coordinates over the prime powers dividing M. Choose nonnegative representatives y,z,w,t; increase t by a sufficiently large multiple of M. Set x=t²-3y-4z≥0. The new x has the required residue, the linear relation holds exactly, and the squared sum retains residue n. QED.

**Consequence:** the represented set is dense for the profinite congruence topology. This rules out a fixed-modulus obstruction, not size-dependent or real nonnegativity obstructions. It does not provide a bound on the smallest representative of n's residue or an exact witness of norm n. To solve the converse, pursue genuine size control (e.g. quaternion transformations with a positivity argument or a quantitative count). Avoid spending further effort on finding an impossible single-modulus exclusion.

Independent finite computation performed this sprint: complete coverage for moduli 8,16,32,64,128,256 with the original two congruences; Q alone covers all residues modulo 3,5,7,11,13,17,19,23,25,27,49,81,121,125,169,243,343. These computations are not the proof of the unbounded theorem. OEIS A335624 currently links a computer-assisted proof claim by Julio Sotomayor (2026); the full argument was not accessible in this session and its status/priority is unverified. https://oeis.org/A335624

## Further tracks

### A341092 (Pascal)
If four distinct increasing coefficients a,b,c,d form an arithmetic progression, a>0 implies c<2b. In the increasing half-row, write b=C(n,j), c=C(n,l), j<l≤floor(n/2). Then C(n,j+1)≤c<2b. The recurrence (j+1)C(n,j+1)=(n-j)b implies n<3j+2, i.e. j>(n-2)/3. Consequently the second index of any possible progression must lie in the central portion of the row. This is a uniform restriction, not an exclusion of arbitrary gaps. It may already follow from the previous middle-pair filter; no novelty claimed.

### EFX E01/E02
Given a partial EFX allocation and an unenvied recipient r, let D_i=v_i(A_i)-v_i(A_r)≥0 for i≠r. Appending a new nonnegative good g to r preserves EFX exactly when for each i≠r and h∈A_r, v_i(g)≤D_i+v_i(h). Removing g leaves the old unenvied bundle. Removing h leaves A_r+g-h. Other comparisons do not worsen; the recipient's own value only rises. This weakens the old common-minimum condition to recipient-specific slack. It does not ensure the existence of a recipient satisfying the inequality. A search should test this exact criterion rather than demand common rankings.

### Erdős–Straus
Let n≡1 (mod 24), x=(n+3)/4 and N=nx. Then N≡1 (mod 3). If q|N and q≡2 (mod 3), write a=q,b=N²/q. Both a,b≡2 (mod 3), ab=N². The existing residual-pair equivalence for d=3 supplies y=(N+a)/3,z=(N+b)/3 and 4/n=1/x+1/y+1/z. Thus it suffices in this branch that x has a prime divisor congruent to 2 modulo 3. This is an elementary sufficient certificate, not a proof for all remaining primes.

### Erdős 7 and Erdős–Gyárfás
For a covering of a common period L by distinct moduli d_i, the CRT shows that a subset of pairwise coprime moduli has joint overlap L/product(d_i), regardless of chosen residues. Exact inclusion-exclusion over a pairwise coprime group yields union size L(1-product(1-1/d_i)); replace the sum bound for this group by the exact expression. Noncoprime groups require compatible residues. This does not rule out every cover.
For a graph with no C4, each unordered pair of vertices has at most one common neighbor. Counting pairs at every vertex gives sum_v C(deg(v),2)≤C(N,2), so for minimum degree δ, δ(δ−1)≤N−1. This is classical and weaker than published certified finite exclusions; the 2026 preprint https://arxiv.org/abs/2609.04686 reports a DRAT-certified lower bound of 24 vertices. Do not count this elementary bound as frontier progress.

### Perfect cuboid
A primitive integer cuboid must have precisely one odd edge: at most one by the face equations modulo 4, at least one by primitivity. Every even edge is divisible by 4, since its face with the odd edge has an odd diagonal, and odd squares modulo 16 are 1 or 9. More directly, even squares are 0 or 4 modulo 16; the difference of two odd squares is 0 or 8, forcing 0. Classical obstruction, no general resolution.

### Lonely Runner
A modular certificate for k positive integer relative speeds: if an integer q with 2≤q≤k+1 divides none of the speeds, t=1/q has clearance at least 1/q≥1/(k+1). This supplies a simple sufficient subfamily, not a solution for speed lists with no such q.

### Quantum mechanics: four-party AME, SIC
Over a finite field F of cardinality d≥3 choose a∈F\{0,1}. The array (u,v,u+v,u+a v), over F², projects bijectively onto every pair of columns. The six determinants (up to sign) are 1,1,a,1,1,a−1, all nonzero. The state d^{-1} sum_{u,v}|u,v,u+v,u+a v> is normalized. For any balanced cut, the complementary labels are unique, so all off-diagonal entries of its reduced matrix vanish; each retained pair appears exactly once, with diagonal weight 1/d². This gives AME(4,d) for finite-field sizes d≥3. Known construction, not a new AME existence discovery. See https://mathworld.wolfram.com/AbsolutelyMaximallyEntangledState.html and https://huberfe.github.io/ame/ . The Lean draft checks the algebraic injectivity core, not the entire Hilbert-space semantics.
A naive tensor product of SICs cannot be SIC in product dimension when both factor dimensions exceed one: trace overlaps for labels differing in both components differ from overlaps for labels differing in only one. Continue with genuinely coupled constructions.

### Emergence of 3D / direction of time
No new unconditional dimension-selection theorem. The radial model still admits d=2; a separate lower-bound mechanism is required. In a finite stationary Markov chain with full-support stationary weights π, if an observable S is nondecreasing along every positive-probability edge, stationarity gives sum_{i,j}π_i P_ij(S_j-S_i)=0. All summands are nonnegative, so S_j=S_i on every positive edge. In a communicating class it is constant. This extends the reversible permutation obstruction; actual thermodynamic arrow needs assumptions outside this stationary model.

### Economics E05/E06
E05: for recurrence x_{t+1}=a x_t−b x_{t−1}, let r=|a|+|b|<1 and M_t=max(|x_t|,|x_{t−1}|). Then |x_{t+1}|≤rM_t, M_{t+1}≤M_t and M_{t+2}≤rM_t. Therefore M_{2k}≤r^k M_0. Sufficient stability, not the exact Schur region.
E06: if |b_{t+1}|≤ρ_t|b_t|+(1−ρ_t)D and 0≤ρ_t≤1, subtract D and induct to obtain |b_t|≤D+(|b_0|−D) product_{j<t}ρ_j. No fixed uniform contraction needed; convergence to the envelope follows if the product tends to zero (e.g. sum(1−ρ_t)=∞). Conditional model, no macroeconomic forecast.

### Biology B04, B05
For finite competitive networks x_i'=x_i+α_i x_i(1−x_i−sum_{j≠i}β_ij x_j), take 0<L≤1, 0≤α_i≤1 and β_ij≥0 with each off-diagonal row sum ≤1−L. If all x_j∈[L,1], the competitive pressure lies in [0,1−L]. The two-coordinate box proof then applies to every coordinate simultaneously, and induction gives persistence in [L,1]^N for time-varying coefficients with these bounds. This is an abstract sufficient criterion, not an empirical ecological result.
B05: linear two-channel identification remains governed by nonzero determinant; near-zero determinant amplifies noise. Extend to singular values for higher dimension, not an unconditional biological identification claim.

### Medicine M05, M08
M05: for two abstract states with transitions a out of state 1 and b into it, x'=(1−a)x+b(1−x), 0≤a,b≤1. A fixed point satisfies (a+b)x=b; if a+b>0 it is uniquely b/(a+b). Deviations multiply by 1−a−b. Convergence holds if 0<a+b<2, while a=b=1 yields alternating states unless at equilibrium, and a=b=0 makes every state fixed. Model only; no antimicrobial efficacy claim.
M08: if feasible uncertainty sets correlate prevalence/sensitivity/false-positive rate, the rectangular worst-corner bound remains sufficient when the feasible set is contained in the box but need not be necessary. A correlated feasible-set optimization is required. No patient data or clinical validation.

## Scope / reproducibility
No exhaustive new pass over all 102 targets; the high-priority eight mathematical/physics tracks plus selected applied models were advanced or assessed. Keep all existing registry entries. Priorities are ordinal, not estimated proof probabilities. The Lean draft and audit changes are on a review branch, not main; run the pinned CI before any verified-count upgrade.
