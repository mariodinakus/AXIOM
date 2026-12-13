# Research ledger — 2026-12-13

Proof status: DRAFT → kernel checked → statement fidelity reviewed. Novelty is a separate axis: known / reproduction / candidate new / independently reviewed. A passing build is not evidence of novelty. Never label an unresolved theorem solved on a finite test or weakened statement.

| Track | Initial output | Status | Novelty |
|---|---|---|---|
| Erdős (20) | Candidate IDs in research/targets.json; excludes accepted cases listed in benchmark README | literature triage | none |
| OEIS (50) | Candidate IDs in research/targets.json; not verified open today | literature triage | none |
| Perfect cuboid | mod-4 obstruction | draft | known |
| Erdős–Gyárfás | K4 base case, full statement | draft | known |
| Erdős–Straus | multiples of 2 and 3, full statement | draft | known |
| Lonely runner | one relative runner | draft | known |
| SIC-POVM | tetrahedral Bloch geometry | draft | known |
| Maximal entanglement | Bell reduced entries | draft | known |
| Spatial dimension | conditional radial stability sign | draft | known, conditional |
| Arrow of time | reversible counterexample to universal monotonicity | draft | elementary |

Next: reconcile each candidate against current primary catalog, copy exact upstream formal specification with provenance and license, exclude previously solved cases, develop reductions and independent proof attempts. For cuboid, strengthen parity to at most one odd edge. For Straus, cover more residue classes. For lonely runner, use distance-to-nearest-integer and positive time. For SIC, bridge Bloch geometry to positive rank-one operators and extend dimensions. For AME, specify (n,d) and all balanced reductions. For dimension selection, derive stability from an explicit effective potential and test d=2; do not claim uniqueness. For arrow of time, define entropy and coarse-graining and identify necessary initial-condition assumptions.

## Literature and sources
- https://arxiv.org/abs/2605.22763 — AI-driven formal proof search, 9/353 Erdős and 44/492 OEIS reported.
- https://arxiv.org/abs/2608.11941 — OEIS Open benchmark.
- https://github.com/epoch-research/LeanOpenProblems-results — candidate provenance and accepted attempts. Benchmark snapshot is not the current mathematical status.
- https://www.erdosproblems.com/ — current Erdős catalog.
- https://oeis.org/ — original sequence and conjecture provenance.
- https://github.com/google-deepmind/formal-conjectures — upstream formal statements.
- https://github.com/leanprover-community/physlib/commit/9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0 — pinned physics dependency; physics library not yet used by the initial algebraic modules.

## Verification
Build and print axioms; reject placeholders and nonstandard axioms. Initial proof scripts are not yet verified. No claim of original mathematical discovery.

## Applied research expansion — 2026-12-13
Added 24 targets, including the documented EFX open conjecture family, and nine baseline theorem drafts. See [applied ledger](research/APPLIED.md). No new scientific discoveries claimed; all nine drafts require CI.

## Parallel sprint 1
CI run 49045458141 failed because real division in debtNext and selection required noncomputable definitions. Patched both. Added 15 theorem drafts (36 audit targets total): classical Straus residue and scaling reductions, cuboid parity, positive runner time, cycle monotonicity, quantum algebra, general reversible no-go, dimension-2 counterexample to uniqueness from stability alone, EFX for at most one good per agent, debt iff, strict selection, feasible SIR positivity, explicit observation nonidentifiability. All are known/elementary or baseline results, not claimed novel. A325046 is flagged for prior-proof scope review (OEIS links Sela Fried 2025). No full open conjecture resolved; Erdős and OEIS registry needs further exact statement triage. Straus reference: https://arxiv.org/abs/2508.07383. CI required before verification.

## Parallel sprint 2 — 2026-12-13
Added 16 drafts; 52 total audit targets. Classical Erdős–Straus congruence reduction: n>=2 outside residue 1 modulo 24 (23/24 residue classes, not a probability of solving the conjecture); equivalence to the remaining class. Modulo-three cuboid obstruction, graph embedding, binary purity minimizer, conditional dimension bound and closed-chain monotonicity, robust debt condition, EFX special case, selection interval, and SIR/identifiability conditions. Results are baseline/known, no originality claim. Registry: Erdős #3 and #20 listed open in indexed June 2026 catalog snapshots; A325046 is reported solved externally (https://lefttosolve.com/p/oeis-a325046), excluded from original-discovery queue pending proof scope review. No proof attempts for the other candidate entries in this sprint. Prior run #4 still in progress at authoring; all new scripts require CI.

## Parallel sprint 3 — 2026-12-13
Baseline commit 5088e30b7b24718f2752b980a02265e0ce068f24: GitHub Actions run 49046035398 completed successfully (52 audited theorem targets). Added 13 new drafts; total 65 targets pending next CI. Classical mod-120 reduction leaves 1 and 49 (known; compare Elsholtz–Tao DOI 10.1017/S1446788712000468 and Ionascu, https://www.csm.ro/reviste/Revue_Mathematique/pdfs/2011/1/Ionascu.pdf). Cuboid: at least two sides divisible by 3. Other drafts: periodic orbit no-go, tetrahedral centering, three-level purity inequality, debt path monotonicity and buffer, selection complement, two-channel identifiability. No novelty claims; medical model abstract. OEIS A277223 externally reported refuted in Lean, A070823 squarefree-factor counterexample reported; exact scope review pending. These are external results, not AXIOM discoveries. No full independent open problem solution yet; no new graph or Erdős catalog proof in this sprint.

## Parallel sprint 4
14 new theorem drafts (79 audit targets). Classical Mordell reduction modulo 840 and polynomial certificate for a factor pair; formal finite-period certificate for Erdős #7 and precise A341092 no-four-distinct-values statement. Exact independent Python computation for odd common periods <=1000: the sum of reciprocal eligible divisors is below 1 except L=945, where the sum is 65/63. Both moduli 3 and 5 must be used or density is below 1; their intersection has density 1/15 by CRT, hence total union density <=65/63-1/15<1. Thus no distinct odd covering system has an odd common period <=1000. This is a bounded exclusion, not a resolution, and not yet Lean-certified. A341092 checked all rows 0..100 using exact binomial integers and every ordered pair of distinct values; zero 4-term positive-step APs. Row 19's known triple is 3876,27132,50388. Both calculations reproduced with scripts/research_finite.py; novelty unestablished. Added periodic recurrence obstruction, trace-one purity identity, robust debt interval, selection odds and two-channel recovery. Sources: https://www.erdosproblems.com/7, https://oeis.org/A341092, https://erdosproblems.ai/wiki/library/unit_fractions/terzi_1971_conjecture_erdos_straus. No open problem resolved. All new Lean scripts pending CI.

## Parallel sprint 5
Run #7 passed all 65 audit targets; run #8 failed at line 286 in the modular arithmetic step. Replaced that step with a finite Fin 840 certificate; two new Pascal equivalence theorem drafts (81 total audit targets), pending CI. Independently executed Python experiments: A343812 first 20,000 values distinct; no positive-step four-term Pascal progressions in rows 101–400; Erdős #7 sieve through 100,000 (49,999 odd periods 3..99999) ruled out 49,789 by density and 114 more by mandatory coprime overlap, leaving 96 candidate periods, least 3465. Exact computation is not Lean verification. A224515 and A317940 now marked externally proved per primary OEIS entries. A308403's specific counterexample was already reported by Resta in 2019; no discovery claim. Added research/PRIORITIES.md with EFX m=n+1 known special-case proof strategy and prioritization. No original confirmed solution. Sources: https://oeis.org/A343812, https://oeis.org/A341092, https://oeis.org/A224515, https://oeis.org/A317940, https://oeis.org/A308403, https://www.erdosproblems.com/7.
