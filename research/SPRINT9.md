# Sprint 9
CI #16 passed 93 audited targets on c7ec9bebf49f22ac7a3a9b8471770d7670a177f8. Seven new Lean drafts (100 targets). No novelty claimed.

## A289827
Actual exact integer NumPy wheel experiments: 700 lengths 301..1000, 670 survivors after wheel through 17 and 530 after wheel through 19. Thus 170 new exclusions, including every length 301..398 and 72 additional lengths. All starts n>=m are covered by these exclusions since every prime in the interval exceeds 19. Combined with prior Sprint 8 result, contiguous lengths 11..398 excluded. Wheel through 23 timed out, so no additional claims. No Lean certificate for all these lengths yet. Pomerance notes connection to the Hardy–Littlewood prime tuples conjecture (https://oeis.org/A289827); this is not necessarily a promising route to a universal proof.

## A341092
Exact Python computation for rows 401..800 tested 18,726,700 ordered increasing pairs of distinct binomial values from the strictly increasing half-row, searching for 2b-a and 3b-2a in the same row. No counterexample. Both experiments reproducible with scripts/sprint9.py. No novelty or unbounded proof.

## EFX
Draft additive equivalence: EFX iff for all observers i, owners j and goods g in j's bundle, L_ij <= L_ii + v_i(g). Draft invariant: allocating a next good to a recipient unenvied by any observer preserves this inequality when the next good ranks no higher than earlier goods for every observer. The proof uses monotonicity of the observer's own load and the unenvied inequality. This is a known framework for identical ordinal rankings; full allocation construction and cycle elimination still not formalized. See https://www.sciencedirect.com/science/article/pii/S0166218X2300255X and https://arxiv.org/abs/2608.08590. General EFX remains open in this work.

## Other fields
Draft exact witness for two relative runners with speeds v and 2v, v>0: t=1/(3v), both positions at least 1/3 from every integer. This is a restricted instance of the known lonely runner results, not the general case. Draft noise amplification bound for calibrated two-channel inversion; selection endpoints; two-step growth bound. Abstract models only. No new full solution and no progress stage upgrade; previous scores are ordinal.
