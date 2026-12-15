# Sprint 13 — 15 December 2026

## Verification
The corrected Sprint 11 CI run 49639555617 completed successfully (158 audited declarations). Sprint 12 run 49640037172 failed on the absolute-value tokenization in market_lag_two_step. Spaces around multiplication were added, removing the reported parser issue; a successful rerun has not yet been confirmed. Six additional Lean proof candidates bring the audit target to 170. The verified baseline remains 158.

## A335624: exact classification of the inverse-lattice obstruction modulo 13

With a=t² and b²+c²+d²=26n−a², the inverse integral coordinates require
a−3b−4c≡3a+b−4d≡0 mod 13 and a≡b, c≡d mod 2.
The two mod-13 equations imply b=4d−3a and c=9a+10d modulo 13; the remaining two inverse numerators vanish identically modulo 13. The inverse_mod13 and inverse_mod26 Lean candidates encode this fact.

The finite script sprint13_certificates.py enumerates every residue triple modulo 13 and every signed permutation of the 13 admissible line points. For a≠0, normalize (b,c,d) by multiplying each by a^{-1} modulo 13. Thus it suffices to classify a=0 and a=1.

| a | all sphere points | points repairable by signed permutation | excluded square multisets |
|---|---:|---:|---|
| 0 | 169 | 97 | (0,1,12), (0,3,10), (0,4,9) |
| 1 | 182 | 152 | (0,0,12), (1,12,12) |

All entries are exact finite counts, not probability estimates for actual integral representations. The parity requirement is additional: when a is odd, b must be odd and c,d must share parity. For a even, n divisible by 4 and N=26n−a² divisible by 4, every three-square representation has even coordinates. Therefore the modulo-13 orbit criterion is then sufficient for inverse integrality, and the positivity cap from Sprint 12 supplies nonnegative coordinates. Neither the finite classification nor Legendre's theorem guarantees an actual integral triple in a good orbit.

An exact constructive search using the inverse congruences and positivity cap found witnesses for all 240 integers not divisible by 16 in [1151860736,1151860991]. It checked the original norm and linear equations for each accepted witness. Larger planned samples did not finish within the execution limit and are not reported as successes. The first interval is reproducible with scripts/sprint13_cap.cpp. Sprint 10 already checked all n through 10^9; this is a disjoint sample, not a new contiguous bound. No complete converse or novelty claim.

## EFX: fixed-order addition can fail even with every partial allocation available

Valuations (three agents, five goods, all strictly positive):
    (11,2,10,17,14)
    (5,5,2,4,12)
    (6,7,10,10,20)

Exhaustive enumeration of the 81 prefix assignments and 243 complete assignments yields exactly eight EFX assignments in each set. None of the eight partial EFX assignments extends directly by assigning the fifth good to any agent. A complete witness is (0,1,0,1,2), with own utility vector (21,9,20). This rules out any fixed-order append-only strategy that insists every prefix be EFX, even if it stores every possible prefix. It does not refute existence of complete EFX, permit conclusions about other orders, or rule out algorithms with bundle exchanges. Three finite Lean certificate candidates express the no-extension result and two witnesses. They are pending CI; Python enumeration is already complete.

## Medicine
A new exact finite-horizon identity for the two-state update: two trajectories with the same transition parameters satisfy x_t−y_t=(1−a−b)^t(x_0−y_0). The identity applies to the abstract model; no empirical or clinical conclusions.

## Next steps
EFX: investigate minimal exchanges, not merely more prefix branches. A335624: seek a proof that at least one actual three-square representation lands in an admissible orbit with the correct parity; the finite orbit counts alone cannot justify an asymptotic or probability claim. Sources revisited: https://oeis.org/A335624 (external computer-assisted claim still unverified), https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/193/3/113464/on-the-1-3-5-conjecture-and-related-topics (related signed four-square methods). No exhaustive pass over all 102 entries. No merge to main.
