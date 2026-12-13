# Research ledger — 2026-12-13

**Current snapshot** · [Sprint 10](research/SPRINT10.md) · [Verified Lean run](https://github.com/mariodinakus/AXIOM/actions/runs/49099779983) · [All 102 targets](research/progress.csv)

Earlier entries and the opening table record the state at the time of each sprint. The newest evidence supersedes older draft labels.

## Initial scope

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

## Parallel sprint 6
Verified CI #9 on commit 1f591480a0566d70b175db61f318cb8f09255cee: 81 audit targets, all passed. Four new theorem drafts (85 total) for prime-only Mordell reduction, EFX singleton/doubleton allocation certificate, Goldbach count example and analytic gap condition. Theorem drafts not yet CI verified. Independently executed the exact Python/C++ experiments archived as scripts/sprint6_*. Results: odd-cover sieve 49,789 density exclusions +114 single-pair exclusions +52 new disjoint-group exclusions =49,955 exclusions, 44 survivors; minimum survivor 3465. Group corrections by inclusion-exclusion: for pairwise coprime a,b,c the deficit from sum of individual densities is 1/(ab)+1/(ac)+1/(bc)-1/(abc), since CRT intersections have exact densities. Distinct groups can be combined by a union bound. A343812: 50,000 terms, zero collisions. A335226: exact NTT with modulus 998244353, length 2^22; coefficient bound <2,000,001 so no modular alias, no float rounding; no m>22564 through 1,000,000 with 2G(2m)<G(4m); at 22564 counts 293 and 588. Raw odd-prime convention includes m=2 as an additional small exception compared with OEIS program, so only tail claim is asserted. Equality last 11749 (adjacent A335250). A275460 integrality externally reported proved per OEIS, not new. Sources https://oeis.org/A275460, https://oeis.org/A343812, https://oeis.org/A335226, https://oeis.org/A335250, https://oeis.org/A002375. All computational searches are bounded; novelty not established. No new complete open conjecture solution. No new biology, medicine or physics proof this sprint; prioritize deeper mathematical targets rather than padding counts.

## Parallel sprint 7
CI #12 successful (85 theorem targets). Exact local covering sieve reduces 44 survivors to 20, including exclusion of 3465; literature audit shows stronger known bounds, so this is reproduction only. Added a numerical Lean certificate draft (86 total audit targets), written special-case EFX proof, and a 102-entry progress tracker with milestone percentages, not probabilities. No new complete open conjecture solution and no new physics, biology or medicine proof in this sprint; all fields remain tracked. See research/SPRINT7.md for evidence and limitations.

## Sprint 8
Run #14 passed 86 targets. A289827: exact integer wheel computations excluded lengths 11..300 for starts n>=m; longer lengths remain, novelty not established. Seven Lean drafts added (93 audit targets), including small wheel and EFX potential lemmas, model error bound, population identity and reversible obstruction. Updated progress registry. No full open conjecture resolved. See research/SPRINT8.md.

## Sprint 9
CI #16 passed 93 theorem targets. Seven new drafts (100 total), including EFX gap equivalence and ranked greedy step, exact harmonic runner witness, calibrated two-channel noise, selection endpoints and two-step growth. Actual exact finite experiments: A289827 excludes 170 additional lengths (301..1000 range, 530 remaining), through 398 contiguous; 23-wheel attempt timed out. Pascal rows 401..800, 18,726,700 pairs, zero counterexamples. No novelty claim; no full open problem solved. See research/SPRINT9.md.

## Sprint 10 · 13 December 2026

[Run 17](https://github.com/mariodinakus/AXIOM/actions/runs/49048638283) had already passed the previous 100 declarations. [Run 24](https://github.com/mariodinakus/AXIOM/actions/runs/49099779983) verified 140 distinct theorem names and their dependencies. The 40 additions include the A335624 exceptional-family implication and converse reduction, a uniform consecutive-column obstruction in Pascal rows, two complete EFX special cases, positive-speed runner bounds, exact arithmetic and graph certificates, quantum constructions and explicit model bounds.

The C++ searches independently cover A335624 through one billion, Pascal rows through 20,000, and prime-window lengths 11 through 1,288 with unbounded starts. Five finite OEIS benchmark statements were reproduced. No numerical experiment was counted as a Lean proof. Upstream metadata identified three externally proved Erdős targets, which remain separate from AXIOM contributions. The general A335624 converse and the general EFX problem are unresolved here. The spatial-dimension conclusion still depends on an independent lower bound. [Detailed assumptions, prior work, failed checks and next steps](research/SPRINT10.md).
