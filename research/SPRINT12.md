# Sprint 12 — 15 December 2026

Continuation of Sprint 11 on PR #1. The previous CI (run 49637199085, job 152873989436) failed on one Lean type mismatch in variable_contraction_two, at add_le_add_right. Replaced that invocation by linarith only [h]. No other errors were reported in Sprint11.lean in that run. Full build and dependency audit did not pass; do not upgrade the baseline of 140 until a successful new CI. Added six further proof candidates, making 164 audit targets. The written results below are not claims of mathematical novelty.

## A335624: exact orthogonal transformation and positivity cap

Let a=x+3y+4z, b=-3x+y+4w, c=-4x+z-3w, d=-4y+3z+w. The matrix M of this map satisfies M^T M=M M^T=26 I. If a=t² and the original squared norm is n, then

    b²+c²+d² = 26n-t⁴.

Conversely, from an integer triple with that squared sum and a=t², set

    x=(a-3b-4c)/26
    y=(3a+b-4d)/26
    z=(4a+c+3d)/26
    w=(4b-3c+d)/26.

If all four numerators are divisible by 26, this is an integer solution of the original norm and linear equations. One can equivalently check the first two numerators modulo 13 and the two parity relations a≡b and c≡d modulo 2. Indeed the remaining two numerators vanish modulo 13 by substitution in the first two congruences (3 and 4 are units), and modulo 2 the four conditions reduce to the two parity relations.

**Positivity lemma.** If the signed solution has t⁴≥25n then x,y,z≥0. If x<0, 0≤a<3y+4z, so a²<(3y+4z)²≤25(y²+z²)≤25n, contradiction. For y<0, use a<x+4z and coefficient norm 17; for z<0, use a<x+3y and coefficient norm 10. Changing w to |w| preserves both equations. Thus a three-square triple in the narrow cap 25n≤t⁴≤26n satisfying the four inverse congruences suffices.

This is stronger than merely having a signed representation. It is not a necessary cap for general solutions.

### Ordinary three-square obstruction can be avoided for large reduced n

Assume 16∤n. Choose t with 25n≤t⁴≤26n and the following residue:
- If 4∤n, choose t odd. Then 26n-t⁴ modulo 8 is 1,3 or 5, not 7; it is odd.
- If n≡4 mod 8 choose t even; v2(26n-t⁴)=3.
- If n≡8 mod 16 write n=8m, m odd. Choose t≡0 mod 4 if 13m≠7 mod 8. Then (26n-t⁴)/16 is odd and not 7 mod 8. If 13m≡7 mod 8, choose t≡2 mod 4, giving quotient ≡6 mod 8.

The real interval [(25n)^(1/4),(26n)^(1/4)] has length at least n^(1/4)/(4*26^(3/4)), by integrating the derivative of the fourth root. In particular for n≥16^4*26^3=1,151,860,736 its length is at least 4 (the exact expression, not a sharp threshold). For any prescribed residue modulo 4 a nonnegative integer t exists in the interval. Legendre's three-square theorem therefore guarantees some integer b,c,d for this t. The missing step is to guarantee a triple in the inverse-congruence lattice, not just any triple. For n divisible by 16, scaling an available solution by 4 preserves the original constraints. All of these are written reductions only; the Lean candidates cover the norm and cap identities, not Legendre's theorem or the congruence-constrained representation claim.

The inverse integrality cannot simply be assumed: modulo 13, with a=1 and (b,c,d)=(0,0,5), the norm congruence holds but none of the signed permutations of that triple satisfies the two inverse congruences. This finite counterexample invalidates the shortcut that arbitrary three-square representations can always be repaired by signs and permutations.

## EFX: exact counterexample to a greedy welfare extension strategy

Three agents, five goods, valuations by row:

    6 5 1 6 9
    2 1 8 6 9
    7 5 8 1 4

Allocate the first four goods. Enumerated all 3^4=81 assignments, using exact integer arithmetic. Welfare cannot exceed 7+5+8+6=26 (sum of column maxima). Exactly two partial EFX assignments attain 26, with zero-based recipient vectors (2,0,1,0) and (2,2,1,0). Neither admits any direct append of good five to any agent, even without requiring an unenvied recipient. The nonmaximum partial EFX assignment (0,0,2,1), welfare 25, extends to (0,0,2,1,1), which is complete EFX. This is a counterexample to maximizing partial welfare and then appending a good without reallocation, not to the existing unenvied-recipient theorem and not to EFX existence. See script sprint12_efx.py for independent enumeration.

## Applied tracks

E06: full product envelope for time-varying nonnegative contraction factors: x_{t+1}≤r_t x_t+(1-r_t)D implies x_t≤D+(x_0-D)∏_{j<t}r_j. No uniform r is needed. It gives an upper bound on absolute debt if x represents its absolute value and the assumed recurrence inequality holds.

E05: let |a|+|b|≤R≤1 and R≥0. If z=a y−b x and u=a z−b y, then max(|z|,|u|)≤R max(|x|,|y|). Repeating yields convergence for R<1. This is a sufficient condition, not a complete stability region or an economic forecast.

## Numerical verification and next target

The Sprint 11 congruence enumerations were independently rerun in Python in this session: full coverage for moduli 8 through 256 (powers of two), and all 16 listed odd moduli. The prior 2026 external proof claim is indeed linked by OEIS A335624; no independent verification of its full argument. https://oeis.org/A335624

Next research priority: study constrained ternary quadratic representations for the inverse lattice, or a method to move between representations beyond sign permutations. On EFX, preserve alternative partial allocations rather than optimizing welfare alone. No exhaustive new pass across all 102 entries. No empirical claims.
