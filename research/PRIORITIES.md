# AXIOM research priorities · 13 December 2026

## Current queue after Sprint 10

1. **A335624.** The exceptional families are proved. Produce witnesses for nonexceptional numbers outside multiples of 32. A worthwhile first split is by the exponent of two, from zero to four. Keep nonnegativity in the linear-form constraint.
2. **A341092.** Address nonconsecutive triples of index gaps. The current all-row proof only handles gaps (1,1,1). Investigate uniform restrictions before extending brute force.
3. **EFX.** Preserve the verified unenvied-bundle argument and weaken the condition on the next good. Study a checker for the four-agent literature. The serial choice theorem now covers at most n+1 goods.
4. **Number theory and graphs.** Formalize a compressed admissibility certificate for A289827. For Erdős 7, bound forced overlaps. For Erdős–Straus, control both factor congruences. For power cycles, restrict attention to graphs without a pair of vertices sharing two neighbors.
5. **Physics and applied models.** Extend the Hermitian representation to matrix operators. Investigate four-party balanced cuts. Separate unproved dimensional selection and statistical initial conditions from conditional calculations. See [all applied targets](APPLIED.md).
6. **Sources.** Audit the three external Erdős proofs independently. The 50 OEIS entries refer to 49 sequences. Retain the five bounded targets as reproductions and keep them separate from unbounded questions.

The [latest report](SPRINT10.md) supersedes the earlier queue below. The index is ordinal. It does not estimate the odds of solving any conjecture.

## Previous priorities and decisions

No claim that any unsolved general conjecture is almost solved. Priority is a qualitative assessment of a tractable next experiment, not probability.

1. OEIS: triage exact statements and prior AI proofs. Prefer smaller independently testable statements and construct proof/counterexample certificates. A343812: 20,000 distinct values tested, no proof. A341092: test exact equal-sums criterion, not merely distinct indices. A224515 and A317940 have external reported proofs and are not discovery candidates.
2. EFX: known small cases; extend the Lean development to m=n+1. Elementary proof strategy (not yet formalized): for n>=1, m=n+1, fix the order of n agents. The first n-1 each select a most valuable remaining good; the last receives the final two goods. Comparing with a singleton is harmless after removal because all valuations nonnegative. Every singleton holder values their chosen good at least as highly as each of the two remaining goods. The last agent comparing with itself cannot gain from removal. This is a known/simple special case, not general EFX.
3. Erdős–Straus: verified baseline modulo 120, modulo 840 correction pending CI; hard classes may still be genuinely difficult. Search divisor-pair certificates, not residue-class percentages.
4. Erdős #7: finite common-period exclusions; next target 3465 and other sieve survivors. For each L, all moduli are distinct divisors >1. Total coverage <=sum 1/d. If omission of modulus d makes this sum <1, d is mandatory. Any pair of mandatory coprime moduli overlaps in exactly 1/(ab) of a common period by CRT, so subtract that intersection. Bound alone is not a solution.
5. Perfect Cuboid: parity and mod-three obstructions are classical, no contradiction.
6. Quantum/physics: specify full operator models before claiming SIC/AME results; dimensional uniqueness remains conditional.
7. Biology/medicine: prioritize identifiability theorems under explicit assumptions. Abstract model results do not demonstrate clinical efficacy.

Proof status: latest full successful CI was run #7 (65 theorem audit targets). Run #8 failed at the Mordell arithmetic reduction. This sprint fixes the reduction using a finite certificate and adds two draft Pascal lemmas; new CI pending.

## Sprint 6 update
CI #9 passed 81 audit targets. A335226 now has an exact NTT test through 1,000,000; no larger member than 22564 found, but an eventual inequality requires a quantitative analytic error bound, not computation alone. A343812 tested 50,000 values without collision. Erdős #7: 44 candidate periods remain through 100,000, down from 96; use exact residue-class covering solver on 3465 next. The stronger sieve groups mandatory pairwise coprime moduli into disjoint pairs/triples. EFX: small bundle certificate drafted; the existence of greedy allocation must still be formalized. Straus: prime-only hard-class reduction drafted. No general breakthrough or calibrated probability of resolution.

## Sprint 7
CI #12 passed 85 targets. Progress tracker covers all 102 entries. Local Erdős #7 sieve improves to 20 survivors, but literature already excludes the entire range; downgrade brute force as a novelty strategy. EFX serial greedy m=n+1 proof written, not kernel formalized. See SPRINT7.md.

## Sprint 8
A289827 added to active work (index 20), finite-length but unbounded-start wheel bound; literature connects the full target to prime tuple conjectures, so do not equate 290 exclusions with nearness to full proof. Run #14 passed 86 targets. Seven new drafts pending CI.

## Sprint 9
EFX gap equivalence and ranked greedy invariant drafted; no general allocation construction yet. A289827 wheel 19 excludes 170 additional lengths, but further extension is expensive and the universal claim faces a prime-tuples obstruction. A341092 checked through row 800. No progress stage upgrades. CI #16 passed 93 targets.
