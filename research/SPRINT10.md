# Sprint 10 · 13 December 2026

The strongest new result in this repository is one direction of [OEIS A335624](https://oeis.org/A335624). The general converse remains open in AXIOM. No priority claim is made. The numerical searches below are separate from the Lean proofs.

## Four squares with a square linear form

[SunSquares.lean](../Axiom/SunSquares.lean) uses natural numbers, including zero. Write $R(n)$ for the existence of $x,y,z,w,t$ with

$$
x^2+y^2+z^2+w^2=n,\qquad x+3y+4z=t^2.
$$

The zero question asks when $R(n)$ fails. The formal result proves

$$
n=2^{4k+3}m,\quad k\ge0,\quad m\in\{1,3,5,43\}\quad\Longrightarrow\quad\neg R(n).
$$

1. A sum of four squares divisible by eight has four even coordinates. Squares modulo eight are 0, 1 or 4, and no combination with one or more odd coordinates gives zero.
2. In a representation of $8m$, write the coordinates as twice smaller coordinates. The original square root is also even. The smaller coordinates have squared sum $2m$ and linear form twice a square.
3. For $m\in\{1,3,5,43\}$ the smaller coordinates are at most 9, and the new square root is at most 6. A finite Lean decision checks the four bases $8,24,40,344$ simultaneously.
4. For $32m$ the halved sum is $8m$, so all four coordinates are even again. Dividing by four in total gives $R(2m)$. Scaling all coordinates by four gives the reverse implication. Thus $R(32m)\leftrightarrow R(2m)$. The second halving needs the factor 32.
5. The theorem **sun_exceptional_zero** applies the descent at every exponent. **sun_reduced_iff** shows that the entire remaining problem is equivalent to finding a representation for each nonexceptional $n$ not divisible by 32. Zero has the all-zero representation.

**Finite check.** [The integer search](../scripts/sprint10_sun.cpp) checked $0\le n\le10^9$ and found [exactly 27 zeros](sprint10/sun.txt), all predicted. With $L=\lfloor\sqrt{10^9}\rfloor$, enumerate $t^2\le8L$, then $y,z$, and solve for $x=t^2-3y-4z$. A bitset stores all 28,580,754,077 qualifying triples by squared sum, merging equal sums. Shift by the first 65 square values. For every remaining unset bit, test all larger possible $w$ individually. The predicted exception list is consulted only after membership is computed. A separate all-shifts pass agreed through $10^8$. The OEIS entry reports a check through $3\cdot10^6$; that entry alone cannot establish priority for a larger computation.

**Next mathematical question.** A smallest positive counterexample to the converse would exceed $10^9$ if the computation is correct, and cannot be divisible by 32 by the formal descent. A constructive or analytic argument must cover the remaining residue classes with nonnegative coordinates. A representation allowing negative coordinates does not suffice.

## Prime windows and Pascal rows

### A289827

For $n\ge m$, let $P(n,m)$ count primes in $(n,n+m]$. [FiniteSieve.lean](../Axiom/FiniteSieve.lean) establishes a modulo-six upper bound and $P(n,m)<\pi(m)$ for $11\le m\le14$ and all $n\ge m$.

[The larger computation](../scripts/sprint10_wheel.cpp) excludes equality for **all 1,278 lengths from 11 to 1,288**, with no cutoff on $n$. The preceding contiguous range ended at 398. The [204 rows of results](sprint10/wheel.csv) group lengths by $k=\pi(m)$.

- If $n<23$, check each allowed pair directly. Otherwise every counted prime is a unit modulo $W=223092870$, the product of primes through 23. Enumerate the 36,495,360 residues cyclically. The minimum span includes both endpoints. A span larger than $m$ excludes that length.
- This test alone leaves 742 lengths, beginning at 519. For these lengths anchor the set at its first chosen prime, offset zero. All $k$ selected offsets must omit a residue modulo every prime $p\le k$, as every prime in the window exceeds $k$. Zero is occupied.
- At each further prime, an already missing class needs no action. Otherwise branch over **every** nonzero class whose removal leaves at least $k$ options. Deletions preserve earlier omissions. Exhaustion excludes all possible prime patterns. Checking the longest window of a constant-$k$ block suffices when that window fails.
- The exploratory run was stopped after the last complete block ending at 1,288. No assertion is made for larger lengths. The [OEIS discussion](https://oeis.org/A289827) explains why prime tuples are an obstacle to extrapolating the global bound.

### A341092

[IntegerCertificates.lean](../Axiom/IntegerCertificates.lean) proves that no four **consecutive** coefficients in any row have equal successive differences. For a triple starting at column $j$, the binomial recurrence gives

$$
(n-2j-1)^2=3n-4j-1.
$$

For two overlapping triples the two equations force $n-2j-1=2$, contradicting the first equation for $j\ge0$. The argument leaves gaps between indices unrestricted.

[The separate search](../scripts/sprint10_pascal.cpp) covers all rows 0 through 20,000, including nonconsecutive indices. Distinct values appear in increasing order in the first half of each row. For $a<b<c<d$ in arithmetic progression one needs $c<2b$, $a=2b-c$, and $d=2c-b$. The code scans every possible middle pair satisfying the necessary inequality. Full binomial values use GMP. The low-word filter can only admit extra candidates, which are checked exactly. [144,862,569 middle pairs](sprint10/pascal.txt) passed the inequality and none passed the modular filter. The previous search enumerated first pairs, so its counts are not directly comparable. See [A341092](https://oeis.org/A341092).

## Five finite benchmark statements

The 50 benchmark keys refer to 49 sequence IDs. The two A308403 entries concern different pairs of bases. These are independent computations of previously stated finite results. They are outside the Lean dependency audit.

| Key | Exact check | Evidence |
|---|---|---|
| [A262446](https://oeis.org/A262446) | For $4\le n\le100000$ the strict-index pair count is positive. Its unique-representation indices are 4, 6, 11, 21, 54, 253 and 325. A segmented sieve computes [A262439](https://oeis.org/A262439), whose strict increase is checked before a two-pointer search. | [Output](sprint10/bounded.txt) |
| [A281977](https://oeis.org/A281977) | Each integer from 0 to $10^6$ has a witness. Both square conditions and the four-square equation are rechecked individually. OEIS reports an existing larger computation through $10^8$. | [Output](sprint10/bounded.txt) |
| [A251758](https://oeis.org/A251758) | A divisor sieve verifies all 16 requested first occurrences by scanning through 6,678,671. Index 8 is absent from the benchmark list. | [Output](sprint10/bounded.txt) |
| [A308403, first statement](https://oeis.org/A308403) | All integers from 3 to $10^{10}$ occur using powers of 6 and 3 and a positive-index alternating prime sum. | [Output](sprint10/alternating.txt) |
| [A308403, second statement](https://oeis.org/A308403) | At 4,551,086,841 there are 296 eligible exponent pairs for bases 2 and 12. None leaves an alternating prime sum. Resta reported both results in 2019. | [Output](sprint10/alternating.txt) |

For [A008347](https://oeis.org/A008347), take $a_0=0$ and $a_k=p_k-a_{k-1}$. Each parity subsequence increases strictly because $a_{k+2}-a_k=p_{k+2}-p_{k+1}$. Both had passed $10^{10}$ after 882,284,769 primes. This is the stopping certificate for the [alternating-sum search](../scripts/sprint10_alternating.cpp). The two power shifts include exponent zero. Only positive indices enter the bitset.

## Fair division and number theory

**EFX.** For nonnegative additive valuations a complete allocation must meet the inequality after removal of any good, including one worth zero.

- [FairDivision.lean](../Axiom/FairDivision.lean) proves existence whenever every nonempty subset of goods has a common weak minimum for all agents. Maximize total own utility over existing partial EFX assignments. If every bundle has an envier, a cycle permutation improves the total without violating EFX, a contradiction. Append a common minimum to an unenvied bundle. Induction covers any positive number of agents and any number of goods. This is an existence proof. It makes no claim that the maximization procedure is efficient. Compare [Plaut and Roughgarden, Algorithm 6.1](https://bplaut.github.io/EFX.pdf).
- [SerialChoice.lean](../Axiom/SerialChoice.lean) proves existence for arbitrary nonnegative additive valuations when $m\le n+1$. With one extra good, all but one agent pick a favorite in sequence. The last agent gets two goods. After a removal, the remaining singleton in that pair cannot be preferred by any previous chooser. This completes the earlier handwritten lemma. For four agents, the bound is five goods. [Alkassar, Fouz and Mehlhorn](https://arxiv.org/abs/2608.08590) already report up to nine goods. The full four-agent and general EFX problems remain unresolved here.

| Track | Lean result | Gap |
|---|---|---|
| [Erdős 7](../Axiom/FiniteSieve.lean) | Counting one common period gives $L\le\sum_i L/m_i$. | The union bound alone cannot rule out overlapping high-density systems. The upstream integer-ideal formulation still needs an equivalence proof. |
| [Erdős–Straus](../Axiom/IntegerCertificates.lean) | For positive $N,d$, a split $d y z=N(y+z)$ with positive integers $y,z$ is equivalent to $ab=N^2$ and both $d\mid N+a$ and $d\mid N+b$. With $N=nx$, $n+d=4x$, this gives Egyptian denominators. | Existence of suitable factors for every outstanding prime. Compare the [search-depth literature](https://arxiv.org/abs/2608.24035). |
| [Perfect cuboid](../Axiom/IntegerCertificates.lean) | Some edge is divisible by five. Nonzero squares modulo five are 1 and 4, so a repeated residue would violate a face equation. | This is a necessary condition even without the body diagonal. |
| [Erdős–Gyárfás](../Axiom/IntegerCertificates.lean) | Two distinct vertices with two distinct common neighbors give a 4-cycle. | A possible counterexample has codegree at most one. Minimum degree three alone need not force a 4-cycle. |
| [Lonely Runner](../Axiom/Runners.lean) | Any two positive relative speeds admit a common positive time with clearance at least $1/3$. Speeds $v,2v,\ldots,kv$ admit clearance $1/(k+1)$ for any $k$. | The arbitrary-speed result for more than two relative speeds is outside this proof. See [larger external cases](https://arxiv.org/abs/2604.23906). |

## Physics and applied models

| Track | Result and assumptions | Limit |
|---|---|---|
| [Qubit SIC](../Axiom/QuantumCases.lean) | Four Hermitian effects in real coordinates. The two diagonal entries are nonnegative, determinant zero, trace $1/2$, their sum is the identity and distinct effects have trace product $1/12$. | The positive rank-one criterion is expressed by the two-dimensional minors. No general matrix equivalence in Lean or construction in arbitrary dimension. [Reference](https://arxiv.org/abs/0806.0272) |
| [Three-party AME](../Axiom/QuantumCases.lean) | For every positive integer $d$, the real diagonal state with nonzero amplitudes $1/\sqrt d$ is normalized. All three singleton reduced matrices equal $I/d$, including their off-diagonal entries. | $d=1$ is trivial. Three parties do not settle larger balanced cuts. [Definition](https://arxiv.org/abs/1204.2289) |
| [Spatial dimension](../Axiom/ModelBounds.lean) | At the normalized orbit $r=1$, the derivative of $c(r^d-r^4)/r^{d+3}$ is $c(d-4)$. For $c>0$ the restoring sign requires $d<4$. | The model allows $d=2$. An independent lower bound is still required to single out three. |
| [Time direction](../Axiom/ModelBounds.lean) | A globally nondecreasing real observable is invariant under any permutation of a finite state space. Summing over the permutation removes the need to assume recurrence separately. | No derivation of thermodynamic entropy, coarse graining or a low-entropy initial condition. |
| [E06](../Axiom/ModelBounds.lean) | With a uniform contraction $0\le\rho<1$, positive growth denominator and absolute normalized disturbances at most $(1-\rho)D$, the debt recurrence gives $\lvert b_t\rvert\le\rho^t\lvert b_0\rvert+(1-\rho^t)D$. | The inequalities are assumptions at every step. No country data or forecasts. |
| [B04](../Axiom/ModelBounds.lean) | Two abstract competitive coordinates stay in $[L,1]^2$ for all discrete times when initially in that box, with $L>0$, update rates in $[0,1]$ and couplings in $[0,1-L]$. | No persistence claim for arbitrary networks. |
| [M08 and observation error](../Axiom/ModelBounds.lean) | In a binary probability model the worst positive predictive value occurs at minimum prevalence and sensitivity and maximum false-positive rate. A separate two-channel inversion now bounds both recovered components with both measurements noisy. | Only mathematical assumptions are tested. No clinical or empirical validation. |

## Source review and verification

[The registry](targets.json) maps every key to the [benchmark metadata](https://github.com/epoch-research/LeanOpenProblems-results/tree/main/metadata). All 20 selected Erdős statements were checked individually against the named declarations, excluding nearby variants. The upstream Formal Conjectures annotations mark 17 as open and three as solved. The [community catalog](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml) retains an open informal status alongside a Lean reference for those three. The cited declaration was inspected in each linked repository. These external projects were not rebuilt here.

| External work | Upstream statement | Proof link |
|---|---|---|
| Divergent reciprocal sum and progressions | [Erdős 3](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/3.lean) | [OpenAI](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean#L38) |
| Monochromatic sums and products | [Erdős 172](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/172.lean) | [Linked proof](https://github.com/cadamcat/hindman-sums-products-lean4/blob/3064cac5f9133a968482886ab1c7a1d69c16207f/audit/Erdos172.lean#L18) |
| Hypercube Ramsey bound | [Erdős 181](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/181.lean) | [Linked proof](https://github.com/cadamcat/hypercube-ramsey-lean4/blob/ad206e1bf8240c28b538dfe72f10364cbc1591da/HypercubeRamsey/Main.lean#L14) |

The OEIS pass matched all 50 keys and sequence IDs. It did not independently verify every current literature status or prove equivalence to every benchmark Lean definition. The 24 applied entries mix broad directions and specific propositions. No aggregate probability of proof is inferred.

**Verification history.** [Run 17](https://github.com/mariodinakus/AXIOM/actions/runs/49048638283) had already passed all 100 previous targets. The old progress snapshot still said 93. Development runs 18–23 caught a finite-image argument, an already closed graph goal, notation errors, a parity step, an induction label and a negated equality. [Run 24](https://github.com/mariodinakus/AXIOM/actions/runs/49099779983) passed the full build and the exact names and dependencies of 140 distinct Lean theorems at [559d892](https://github.com/mariodinakus/AXIOM/commit/559d89280a042b830c43104f5daaac8a5bfdb737). The [audit](../scripts/check_axioms.py) permits only the three standard dependencies propext, Classical.choice and Quot.sound. It rejects duplicate or missing names even when the total count is unchanged.

**Reproduction.** From the repository root, run `bash scripts/reproduce_sprint10.sh --quick` for smoke tests or `bash scripts/reproduce_sprint10.sh --full` for exact output comparisons. Use a 64-bit C++17 environment with GMP and assertions enabled. The full alternating-sum run needs approximately 2.5 GB of memory. The larger wheel and four-square checks may take several minutes each. Lean verification follows the [project workflow](../.github/workflows/lean.yml). The finite C++ outputs are not Lean certificates.
