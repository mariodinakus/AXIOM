# Sprint 15 — 15 December 2026

## Verification
Run 49643186318 for commit dd5e20c7df13519cbf064be42e98897de0db4f8c completed successfully: 177 audited theorem declarations, including the seven Sprint 14 candidates. Eight further candidates bring the audit target to 185. No successful CI for those eight is yet asserted.

## EFX: sharp unbounded worst-case recourse for one arrival
Use the temporal variant in which all goods already received must be assigned, and the current allocation must be EFX after each arrival. Count recourse as the number of previously received goods whose owner changes, not the assignment of the new good.

Two agents have identical additive valuations. Start with 2k goods, each worth one, for arbitrary positive k. Every EFX allocation must assign exactly k goods to each: if their bundle sizes are r,s, EFX is equivalent to r<=s+1 and s<=r+1, and r+s=2k forces equality. Next add a single good worth H>2k to both agents.

Let r be the number of old goods assigned to the heavy-good recipient in a complete final allocation, and s=2k-r the old goods assigned to the other. The exact count-level EFX predicate is
r<=s and (r=0 or H+r<=s+1) and (s=0 or s<=H+r+1).
The first inequality removes the heavy good, the second removes any old good from the heavy recipient, the third removes an old good from the other agent. For r>0, H+r-1 >= H>2k>=s contradicts EFX. Thus r=0, necessarily: all k old goods formerly assigned to the eventual heavy-good recipient change owner. This lower bound is attained by transferring just those k goods to the other agent and assigning the heavy good alone to its recipient. The resulting allocation is EFX.

Therefore a single arrival can require exactly k reallocations of existing goods, or half the preceding goods, irrespective of how an algorithm chooses its prior EFX allocation or its new heavy recipient. This shows no constant worst-case per-arrival recourse bound is possible for exact prefix EFX with unbounded positive item-value ratios, even for two identical additive agents. It does not settle offline EFX existence, amortized recourse, EF1, or bounded-value-ratio cases. Four Lean candidates formalize the count characterization and sharp bound, not a fully general allocation-function API. The proof is elementary; no novelty or priority claim. Related results on temporal and online fair allocation:
https://www.ifaamas.org/Proceedings/aamas2025/pdfs/p676.pdf
https://arxiv.org/abs/2508.04779
https://arxiv.org/abs/2608.30669

## EFX: a four-move certificate with modest valuations
A deterministic pseudorandom search in this session tested 14,750 matrices across two batches (3 agents, 5 to 8 goods; entries 1..30). A first batch found a three-move example. A second found a four-move example at m=7:
    25 30 23 16 21 28 25
     7 13 29 29  9 14  7
    23 19 27 27 30 11 18
Across all 729 partial assignments and 2187 complete assignments, respectively 59 and 55 satisfy EFX. The partial recipient vector (1,2,1,0,0,2) has minimum Hamming distance four to the restriction of any complete EFX assignment. A witness attaining four is (2,1,1,2,0,0,0). Some other prefixes extend without any moves, so this is not a universal bound over prefix choice. Three Lean candidates encode the prefix, exact lower bound and attainment. The finite certificate script reproduces the example without the discovery search.

## A335624: norm-five rotations remove the mod-13 orbit obstruction, conditionally

Let a=t² and N=26n-t^4. As in earlier sprints, the mod-13 admissible line satisfies a-3b-4c=3a+b-4d=0 modulo 13. For integer quaternion q of norm 5, use the numerator A with A^T A=25 I from Sprint 14. Modulo 13 the transformation A/5 is well-defined, since 5 is a unit with inverse 8. Enumerate all 48 norm-five integer quaternions (two nonzero coordinates of absolute values one and two). Breadth-first search from the admissible line gives:

| normalized a | sphere size | distance 0 | distance 1 | distance 2 |
|---|---:|---:|---:|---:|
|0|169|13|120|36|
|1|182|13|130|39|

For any nonzero a, multiply all triple coordinates by its inverse modulo 13 to reduce to a=1; this commutes with the rotations. Conjugate quaternions give inverse moves. Thus every modular triple can reach the line in at most two norm-five rotations. This statement concerns residues only, not integer triples. The rotation numerators reduce to the identity modulo 2, so any integral norm-five rotation preserves coordinate parities. The BFS does not guarantee a final parity-compatible assignment.

### Exact integrality obstacle modulo five
For an integer triple v, at least one of the 48 norm-five rotations gives an integer triple A v/5 if and only if a coordinate pair has squared sum zero modulo 5. This can be seen directly: each norm-five quaternion has exactly two nonzero components, with absolute values 1 and 2. Its matrix acts, up to signs and coordinate permutation, on one coordinate pair with coefficients 3 and 4 and on the remaining coordinate with coefficient ±5. The pair is divisible by 5 precisely when its ratio is ±2 modulo 5 (including both zero), equivalent to a zero squared sum; the sign choices in the quaternion family provide both possibilities.

Exhaustive enumeration of the 125 residue triples confirms the equivalence and sharp classification by total squared norm N modulo 5:

| N mod 5 | triples | at least one integral rotation |
|---|---:|---:|
|0|25|25|
|1|30|30|
|2|20|0|
|3|20|0|
|4|30|30|

A direct residue proof: the square residues are 0,1,4. A pair summing to zero exists if there are two zeros or both a 1 and a 4; the remaining cases have total 2 or 3 modulo 5. Conversely a zero pair makes the total a square. The eighth Lean candidate formalizes this residue criterion; the full matrix enumeration and modular BFS are computational certificates, not kernel theorems.

Since N = n - t^4 modulo 5, n=3 modulo 5 makes N either 2 or 3, for every t. Thus this entire n class prevents even the first integral norm-five rotation; choosing a different t does not fix that obstruction. For other n residue classes an eligible t residue exists but there is still no guarantee of following the modular shortest path while retaining integrality. Next step: combine different denominators, or prove that good integral triples exist directly. No new large-n contiguous numerical test or complete solution is claimed.

## Scope
All changes are on PR #1 research/sprint11-local-solubility. No merge to main. No exhaustive new review of all 102 registry targets. No general open conjecture is claimed solved, and no new result is claimed globally original.
