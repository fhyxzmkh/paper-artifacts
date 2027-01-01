# The Price of Unknown Future Participation in Differentially Private Prefix Sums

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

[Preprint v1](https://fhyxzmkh.github.io/preprints/roster-dp/) · [PDF](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp-v1.pdf) · [BibTeX](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp.bib) · [Supplement ZIP](https://fhyxzmkh.github.io/preprints/roster-dp/supplement-v1.zip) · [v1 snapshot](https://github.com/fhyxzmkh/paper-artifacts/tree/roster-dp-v1/the-price-of-unknown-future-participation-in-differentially-private-prefix-sums)

## Abstract

A server releases a running sum under user-level differential privacy. It knows the horizon $T$ and learns who participates in each round before releasing that round's sum. Each user contributes at most $K$ times on a public schedule fixed in advance. We compare the minimum total mean squared error of a causal server with that of an oracle given the full schedule. Both use additive Gaussian noise with arbitrary temporal correlations. As $K$ grows, the worst-case ratio over families of schedules is of order $K$ if and only if $\log T=\Omega(K)$, even with one participant per round. With unrestricted participation per round, we obtain sharp bounds for two comparisons. At $K=T$, the ratio of worst-case errors grows as $\log^{3/2}T$, whereas the worst schedule-specific ratio grows as $\log^2 T$. The two rates coincide when we restrict attention to families in which the largest oracle error is at most a fixed factor $\delta>1$ times the smallest. The lower bounds extract an online allocation rule from the noise covariance. A Lean 4 proof establishes the horizon threshold in the covariance model.

## Results and scope

A roster lists the participants in each round. The server knows the finite family of possible rosters, the horizon $T$ and the cap $K$ on each user's visits. Before each release it sees the current participants. Both the causal server and the oracle use additive Gaussian noise independent of the reports. Error is total mean squared error per coordinate.

- **Horizon threshold.** [Theorem 2](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp-v1.pdf#page=2) covers both error comparisons, with one reporter per round or with unrestricted simultaneous participation. As $K$ grows, each worst-case ratio has order $K$ exactly when $\log T=\Omega(K)$. The [Lean proof](anc/formal/Threshold.lean) derives the equivalence from the finite bounds in [Proposition 4](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp-v1.pdf#page=22).
- **Two error comparisons.** [Theorems 1 and 3](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp-v1.pdf#page=2) distinguish the ratio of the two worst-case errors from the worst ratio on an individual roster. At $K=T$, the former grows as $\log^{3/2} T$ and the latter as $\log^2 T$ with unrestricted simultaneous participation. [Section 6.1](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp-v1.pdf#page=12) treats families in which oracle costs are nearly equal. The constants for fixed $1<\delta<2$ can depend on $\delta$.
- **Observed identities.** [Section 7](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp-v1.pdf#page=14) compares a causal server with a blind server that uses one covariance for every roster. The causal optimum saves 0.97%, 0.19% and 0.00% in three short windows. These schedules use measured device availability and a specified scheduling rule. [Appendix D](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp-v1.pdf#page=25) gives a separate burst family where the blind-to-causal ratio approaches $K^2$ for fixed $K$ as $T$ grows.

## Reproduction

The [ancillary directory](anc/) contains the 49 files of the published supplement. From this paper's directory, verify the [manifest](SHA256SUMS) with `sha256sum -c SHA256SUMS`. The [reproduction guide](anc/README.md) gives the full build instructions.

### Formal proof

[Page 15](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp-v1.pdf#page=15) maps the covariance model to Lean 4.37.0. The [Lake project](anc/formal/lakefile.toml) pins Mathlib. Run these commands in a fresh checkout.

```sh
cd anc/formal
lake update
lake exe cache get
lake build Threshold
```

| Result | Module | Declaration in the Roster namespace |
| --- | --- | --- |
| Causal covariance to online allocation | [Gaussian](anc/formal/Gaussian.lean) | `Scan.Family.transfer` |
| Finite public roster family | [PublicLower](anc/formal/PublicLower.lean) | `Draw.public_lower` |
| Oracle comparison at exponential horizons | [Price](anc/formal/Price.lean) | `Oracle.price` |
| Lower bound at all horizons | [LongHorizon](anc/formal/LongHorizon.lean) | `Oracle.all_horizons` |
| Causal upper bounds | [Adaptive](anc/formal/Adaptive.lean) | `Depth.constant_tree`, `Depth.causal` |
| Four error ratios | [Benchmark](anc/formal/Benchmark.lean) | `Depth.worst` |
| Finite inequalities and horizon threshold | [Threshold](anc/formal/Threshold.lean) | `Depth.sandwich`, `Depth.exact_threshold` |

The [verification script](anc/formal/verify.ps1) checks all 27 modules and the axiom lists of 102 declarations. The [recorded report](anc/formal/axioms.txt) lists only propositional extensionality, classical choice and quotient soundness. The paper gives the sharper joint rates in Sections 2–6 and the tree comparison in Appendix F.

### Numerical checks

From this paper's directory, run the following commands in a Python environment. The recorded run used Python 3.13.15.

```sh
cd anc
python -m pip install -r requirements.txt
python -B checks/tables.py
python -B checks/comparison.py
python -B checks/horizon.py
python -B checks/normalization.py
python -B checks/walsh.py
```

- [Tables](anc/checks/tables.py) reproduces the integer bounds for aligned bursts and solves the three replay programs. The [input](anc/checks/replay-input.json) contains maximal participation sets and separate partitions by shared history. [Appendix E](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp-v1.pdf#page=27) explains how these preserve the constraints without device identities.
- [Comparison](anc/checks/comparison.py) checks the common-prefix construction and the row Gram identity in [Proposition 5](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp-v1.pdf#page=25).
- [Horizon](anc/checks/horizon.py), [normalization](anc/checks/normalization.py) and [Walsh](anc/checks/walsh.py) check finite instances of the allocation, covariance and tree arguments.

Compare the output with the [recorded results](anc/results/). Floating-point solver bounds can vary slightly across platforms. The paper source is in [roster.tex](anc/roster.tex) and [authors.tex](anc/authors.tex).

## Citation

```bibtex
@misc{ma2027unknownparticipation,
  title  = {The Price of Unknown Future Participation in Differentially Private Prefix Sums},
  author = {Ma, Kehan and Liu, Ya and Li, Jiefu and Li, Yongchao and Liu, Xianbei and Qu, Bo},
  year   = {2027},
  month  = jan,
  note   = {Preprint, version 1},
  url    = {https://fhyxzmkh.github.io/preprints/roster-dp/}
}
```
