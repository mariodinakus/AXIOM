# AXIOM

Formal mathematics and mathematical models in physics, economics, biology and medicine. The project uses Lean 4 and Mathlib. Physlib is pinned as a dependency. The current model proofs use Mathlib.

**13 December 2026 · Sprint 10**  
[140 distinct theorems audited](https://github.com/mariodinakus/AXIOM/actions/runs/49099779983) · [Research results](research/SPRINT10.md) · [102 tracked targets](research/progress.csv) · [Priorities](research/PRIORITIES.md)

## Main results

- [A335624](Axiom/SunSquares.lean) · The four predicted families of zeros are proved for every exponent. The converse reduces to nonmultiples of 32. An independent exact search through one billion found 27 zeros, all predicted.
- [EFX](Axiom/FairDivision.lean) · Complete allocations exist for nonnegative additive valuations with common minimum goods in every subset. [Serial choice](Axiom/SerialChoice.lean) covers arbitrary rankings for at most one more good than agents.
- [Pascal](Axiom/IntegerCertificates.lean) · Four consecutive coefficients cannot form an arithmetic progression in any row. Nonconsecutive cases were tested through row 20,000.
- [Quantum cases](Axiom/QuantumCases.lean) · Qubit SIC in Hermitian coordinates and the three-party real AME construction for every positive local dimension.
- [Model bounds](Axiom/ModelBounds.lean) · The radial restoring criterion allows dimension two. Finite reversible dynamics constrain monotone observables. Debt, competition and observation bounds rely on stated mathematical assumptions.

No complete original resolution of a general open problem is claimed. The audit checks Lean declarations. Novelty, equivalence to external statements, finite computations and empirical validation are separate questions.

## Research records

| Record | Purpose |
|---|---|
| [Ledger](RESEARCH.md) | Historical claims, corrections and evidence |
| [Candidate registry](research/targets.json) | 20 Erdős statements and 50 OEIS benchmark entries spanning 49 sequence IDs |
| [Applied questions](research/APPLIED.md) | 24 targets including concrete next steps |
| [Progress JSON](research/progress.json) | All 102 entries including the eight mathematics and physics tracks |

## Verification

Run the following commands at the repository root with the pinned Lean toolchain.

```bash
lake update
lake exe cache get
lake build
lake env lean Axiom/Audit.lean > axiom-audit.txt
python3 scripts/check_axioms.py axiom-audit.txt
```

See the [Lean workflow](.github/workflows/lean.yml). For the independent numerical searches use `bash scripts/reproduce_sprint10.sh --quick` or `--full`. See [Sprint 10](research/SPRINT10.md) for requirements and limits.
