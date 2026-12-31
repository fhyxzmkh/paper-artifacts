# Ancillary files

This directory accompanies the paper *Collusion Raises the Round Complexity of Locally Private Selection*. It contains two Lean 4 modules that prove key steps of the proofs, and thirteen Python scripts with finite checks. The appendix "Scope of formal verification" of the paper maps each step to its Lean declarations.

## Contents

```
lean/CoreProof.lean    namespace Disclosure, 11 declarations with an axiom report
lean/Protocol.lean     namespace Audit, 15 declarations with an axiom report
lean/lakefile.toml     Lake project that pins Mathlib
lean/lean-toolchain    leanprover/lean4:v4.37.0
checks/*.py            finite checks, Python 3.10 or later, standard library only
```

## Lean modules

`CoreProof.lean` proves the following steps of the converse through the critical point.

- `near`: the nearly common replies lemma. For any finite set of candidates and finite output set, normalized laws with a positive baseline `q`, `q <= E * P i` and positive deviations at most `t = d_1`, and `0 < d <= t`, there are a positive normalized law `F` and legal laws `M i` with
  `sum_i KL(F || (P i + d M i)/(1+d)) <= (4E/t^2) ((t-d)^2 sum_i w_i + sum_{i<j} w_i w_j)`,
  where `w_i` is the chi-square energy relative to `q`. The helpers `spread`, `point`, `collapse` and `pairs_eq` prove the bound on the column excess, the pointwise logarithm bound, the constant and the identity for the pair sum.
- `average`: the averaged divergence of one channel, from given one- and two-label inclusion probabilities.
- `cap`: the margin `3 sqrt(NL)` between the cap and the expected number of marks.
- `fallback`: on a finite tape, two strategies that agree outside overflow have failure probabilities that differ by at most the overflow probability.
- `posterior`: an equal prior on the old set and a kernel that is constant on the new set and zero outside give the uniform law on the new set.
- `levels`, `mesh`: the inequalities for the real level sizes and their roundings.
- `path`, `absorb`, `converse`: from the budget on each path, the level inequalities and the information comparison `info`, which is a hypothesis, the conclusion `N >= U L / (160 C)` with `U = R Psi`.

`Protocol.lean` proves the following steps.

- `marked_chain`, with `mask_likelihood` and `odds_integrate`: for any finite adaptive tree of common branches and single replies whose branches do not read the marks, the relative entropy of the whole transcript equals the expected sum of the divergences of the replies with the marks integrated out. Common branches contribute zero.
- `replay_prefix`, `routing`, `fresh_block`, `all_erased`: a coloring prefix depends only on the flags already exposed, occurrences routed by the color of their earlier endpoint form disjoint blocks, a prefix likelihood that reads only old variables cancels, and a block of flags is erased entirely with probability `rho^k`.
- `color`, `conditional_color`, `drop`: given a lower bound `nu` on the mean number of available colors, a specified color has conditional probability at most `exp(-nu/8) + 2/nu`, and no color is available with probability at most `exp(-nu)`.
- `simulate`, `honest_invariant`, `tilt_pos`, `posterior_tv`: the tilted posterior over triples can be computed from the public laws and the marked instructions alone, it is the same for any two tables that agree on the marked instructions, its normalizer is positive, and the sum of its absolute differences from the reweighted prior equals `|f - 1|`.
- `hybrid`: the algebra of the cost of the final screening batch in the hybrid protocol.

Each declaration states its hypotheses in the source. The paper derives these hypotheses from the model, proves the remaining steps and assembles the theorems.

### Building

The modules use Lean 4.37.0 and Mathlib commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. In a fresh copy of the `lean` directory run

```
lake update
lake exe cache get
lake env lean CoreProof.lean
lake env lean Protocol.lean
```

With an existing build of Mathlib at the same commit, set `LEAN_PATH` to the `.lake/build/lib/lean` directories of Mathlib and its dependencies, separated by the platform path separator, and run `lean CoreProof.lean` and `lean Protocol.lean`. Each run exits with code 0 and prints one axiom line for each of its declarations. Twenty-five of the 26 declarations depend only on `propext`, `Classical.choice` and `Quot.sound`, and `Audit.replay_prefix` depends on no axioms.

## Finite checks

Run each script from the `checks` directory with assertions enabled, for example `python -B votes.py`. The script `run.py` runs six of them in sequence. Each script prints counts of the cases it checked and ends with a line that reports success.

| Script | What it checks |
|---|---|
| `votes.py` | The two nomination rules on all eight rounded triples, the identity for joint errors, the vote probabilities behind the threshold `d_2`, the witnesses for the bounded gap class, and the conditional honest means for labeled Polya urn views |
| `endpoint.py` | The reverse chi-square bound behind the nearly common replies lemma on many finite channels and all partitions, exact counterexamples to matching with a single heavy label, and the chain rule on an adaptive roster |
| `envelope.py` | The nearly common replies bound on randomly generated full-record channels with exact arithmetic, the coupling of a fixed roster with the global fallback, and the failure of conditioning on the cap |
| `balance.py` | The block cost recurrence near the threshold against an exhaustive search, the nested-subset transitions with rational sizes, and the cap margins including `b = d_1` |
| `window.py` | The exponents of the proposition on approaching the transition by an exponent search, the floors of the lower schedule, the integer cost bounds of the hybrid protocol and the two-batch exponents `1 + min{a, 1/3}` |
| `hidden.py` | The integer schedule of the hybrid protocol with hidden preliminary batches, in logarithmic coordinates for very large `R` |
| `screening.py` | The signed-sum comparison and rank argument below the critical odds, the screening schedule, and the conditional second moment used in the first-crossing converse |
| `rounds.py` | The ex ante marks and the sequential reference law, the uniform conditional winner, the budget correction, the energy argument with many winners, and the rounding of the recursion for up to 12 batches |
| `partition.py` | Erasure of parallel edges, deferred exposure of flags, the pruning tail, domination by global ranks, and the chain rule with a nested prior and adaptive skips |
| `ordering.py` | The auxiliary, reordered and budget-corrected experiments of the posterior choice of rivals, with a public histogram and with independent heterogeneous laws |
| `mixed.py` | An exact two-batch example that alternates the hidden and public transitions of the disclosure converse |
| `allocation.py` | The bounds on disclosure weights, the real and integer block schedules, a comparison with an exact optimum of the stylized cost, and the constants of the confidence bound |
| `run.py` | Runs `votes`, `rounds`, `partition`, `ordering`, `allocation` and `mixed` |

The scripts check finite instances and exact identities. The asymptotic statements are proved in the paper.
