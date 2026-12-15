# Sprint 14 — 15 December 2026

## Verified baseline
GitHub Actions run 49641036245 completed successfully for commit 1f9effd7d90dafbb7417df4975f5f115dce94c0f. The 170 declaration audit is now the verified baseline. Seven additional candidates in Axiom/Sprint14.lean bring the target to 177; no new successful CI is assumed.

## A335624: parity and a limitation of quaternion repair

### Exact modulo-26 classification
For a=t², a triple with norm congruent to -a² modulo 26 must satisfy the two mod-13 inverse congruences and a=b, c=d modulo 2 after some signed permutation. Enumerate triples modulo 26 and classify by the number k of odd coordinates. Representative a values 0,1,4,13 exhaust the zero/nonzero mod-13 and parity cases: multiply the triple modulo 26 by a unit with the desired mod-13 value, preserving parity, to pass between the nonzero cases.

| a | k | sphere points | repairable |
|---|---:|---:|---:|
|0|0|169|97|
|0|2|507|291|
|1|1|546|456|
|1|3|182|152|
|4|0|182|152|
|4|2|546|456|
|13|1|507|291|
|13|3|169|97|

The finite test shows that imposing parity as well does not further shrink the set repairable by signed permutation within each parity-count class: it is already exactly the mod-13 repairable fraction. This does not imply equidistribution of actual integral representations. The script sprint14_certificates.py reproduces the enumeration.

### Obstruction to repeated norm-13 quaternion rotations
Assume t is divisible by 13 and 13 does not divide n. Then N=26n-t^4 has 13-adic valuation exactly one. Any integer triple v with squared norm N reduces to a nonzero isotropic vector modulo 13. There are 14 isotropic projective lines: six have a zero coordinate, eight have none. By Sprint 13 the former are the bad lines, which cannot meet the inverse congruences after signed permutation; the latter are good.

For an integer quaternion q=(a,b,c,d) of norm 13, let A be its 3-by-3 rotation numerator (the usual conjugation on pure imaginary quaternions). A^T A=A A^T=169 I. An integral rotation v'=A v/13 preserves N. Necessarily A v=0 modulo 13, and A^T v'=13 v=0 modulo 13. Since v' has norm N, its reduction is also nonzero.

Enumerated all 112 integer quaternions of norm 13 (every coordinate lies in [-3,3]). For each A, exactly one of the 14 isotropic lines is in the kernel of A modulo 13, and exactly one in the kernel of A^T. The finite certificate checks that these two lines either both have a zero coordinate or both have none. There are 44 distinct directed line edges. Thus an integral rotation by any such quaternion preserves bad versus good; arbitrary finite chains of these rotations and signed permutations preserve the distinction. This rules out the proposed repair mechanism in this precise case. It does NOT rule out quaternions of other norms, nonintegral intermediate rotations, or the existence of another good representation of N. The complete finite classification is a Python certificate, not yet a Lean theorem. Four Lean drafts cover the underlying norm and inverse identities.

An attempted contiguous cap experiment starting at 10^10 did not complete within the execution limit. No additional bound or successful sample is claimed.

## EFX: exact lower bound on recourse from a specified prefix

For the Sprint 13 instance, all 81 partial assignments and 243 full assignments were enumerated again. For each of the eight EFX prefixes, compute the minimum Hamming distance to the restriction of any complete EFX assignment (ignore the new good). Seven have minimum distance one. The prefix (1,0,0,2) has minimum distance two: no full EFX allocation is attainable by moving at most one previously allocated good. The complete EFX allocation (0,2,0,2,1) changes exactly two old recipients, proving sharpness for this prefix. Three new finite Lean proof candidates encode prefix validity, the lower bound and attainment. This is not a two-move lower bound when the algorithm can freely choose its prefix; seven other prefixes only need one move. Not a general impossibility result for EFX.

## External research update
Left to Solve lists two verified reduction steps H3 and H4 of oeis-a335624.R1, recorded on 14 Dec 2026 at 05:31 UTC, attributed to deepqntm, PR 184541:
https://lefttosolve.com/a/deepqntm?kind=batch
https://lefttosolve.com/solved/step
These are described as individual verified steps, not a confirmed proof of the original conjecture. The exact statements and certificates could not be independently retrieved in this session. OEIS also indexes a 2026 computer-assisted proof claim by Julio Sotomayor, not independently verified here: https://oeis.org/A335624. The related ternary-form literature is https://arxiv.org/abs/1710.08763.

## Scope
The main branch remains unchanged. No general conjecture is claimed solved, no priority claim, and no new exhaustive survey of all 102 targets. Next step: explore rotations with other denominators or direct ternary quadratic form/coset results, and study EFX exchange paths beyond append-only strategies.
