# Research ledger — 2026-12-13

Proof status: DRAFT → kernel checked → statement fidelity reviewed. Novelty is a separate axis: known / reproduction / candidate new / independently reviewed. A passing build is not evidence of novelty. Never label an unresolved theorem solved on a finite test or weakened statement.

| Track | Initial output | Status | Novelty |
|---|---|---|---|
| Erdős (20) | Candidate IDs in research/targets.json; excludes accepted cases listed in benchmark README | literature triage | none |
| OEIS (50) | Candidate IDs in research/targets.json; not verified open today | literature triage | none |
| Perfect cuboid | at most one odd edge | kernel checked | known |
| Erdős–Gyárfás | K4 base case, full statement | draft | known |
| Erdős–Straus | reduction to primes ≡ 1 mod 24 | kernel checked | known |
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

## Sprint 2 — first green build
CI run 49047337369 succeeded: `lake build` passed and all 42 audited theorems depend only on `propext`, `Classical.choice`, `Quot.sound`. All 42 are now **kernel checked**. Statement fidelity review is still pending. Fixed the EFX injectivity proof (run 49045793091). New theorems, all known/classical and not novel:
- `cuboid_at_most_one_odd`: a perfect cuboid has at most one odd edge.
- `straus_two_mod_three`, `straus_five_mod_eight`: classical identities for n ≡ 2 (mod 3) and n ≡ 5 (mod 8).
- `straus_not_one_mod_24`: every n ≥ 2 with n ≢ 1 (mod 24) is covered.
- `erdos_straus_iff_primes_one_mod_24`: the full conjecture is equivalent to its prime cases p ≡ 1 (mod 24). This is a reformulation and does not resolve the conjecture.
- `one_runner_nearest`: one-runner case with the true circle metric (distance to the nearest integer).
No open conjecture is resolved.
