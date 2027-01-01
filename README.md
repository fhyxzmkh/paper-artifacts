# Paper artifacts · 论文复现材料

## Papers · 论文目录

### [One-Bit Mean Estimation under Dropout: A Criterion for Sublinear Auxiliary Communication](./one-bit-mean-estimation-under-dropout-a-criterion-for-sublinear-auxiliary-communication/)

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu · Preprint v1 · 2027-01-01

A server receives one count of positive threshold comparisons per coordinate. Under a dispersion-dependent risk bound and a small bias requirement, the worst-case expected length of a joint auxiliary message can be sublinear in the dimension if and only if the dropout fraction vanishes. One aggregate parity per coordinate suffices for exact unbiasedness.

**Keywords · 关键词** distributed mean estimation, correlated quantization, dropout, conditional mutual information, variable-length coding.

[Paper / 论文](https://fhyxzmkh.github.io/preprints/onebit-dropout/) · [PDF](https://fhyxzmkh.github.io/preprints/onebit-dropout/onebit-dropout-v1.pdf) · [Lean 4](./one-bit-mean-estimation-under-dropout-a-criterion-for-sublinear-auxiliary-communication/anc/formal/) · [Reproduction / 复现](./one-bit-mean-estimation-under-dropout-a-criterion-for-sublinear-auxiliary-communication/anc/README.md) · [BibTeX](https://fhyxzmkh.github.io/preprints/onebit-dropout/onebit-dropout.bib)

### [The Price of Unknown Future Participation in Differentially Private Prefix Sums](./the-price-of-unknown-future-participation-in-differentially-private-prefix-sums/)

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu · Preprint v1 · 2027-01-01

A server releasing a private running sum learns who participates one round at a time. Compared with an oracle that knows the full schedule, its worst-case error grows by a factor linear in the participation cap if and only if the horizon is at least exponential in that cap. This threshold holds even with one participant per round.

**Keywords · 关键词** user-level differential privacy, continual observation, prefix sums, online algorithms, Gaussian mechanisms.

[Paper / 论文](https://fhyxzmkh.github.io/preprints/roster-dp/) · [PDF](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp-v1.pdf) · [Lean 4](./the-price-of-unknown-future-participation-in-differentially-private-prefix-sums/anc/formal/) · [Reproduction / 复现](./the-price-of-unknown-future-participation-in-differentially-private-prefix-sums/anc/README.md) · [BibTeX](https://fhyxzmkh.github.io/preprints/roster-dp/roster-dp.bib)

### [The Bit Cost of Robust Hypothesis Testing: Additive Summaries of Partial Rankings](./the-bit-cost-of-robust-hypothesis-testing-additive-summaries-of-partial-rankings/)

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu · Preprint v1 · 2027-01-01

Two collections of rankings can have identical counts at every position and still disagree on which label tends to come first. We determine the extra bit cost of preserving robustness to whole-report replacements. For reports listing $d$ of $K$ labels, the first saving over the comparison baseline occurs when the number of omitted labels reaches order $K^{3/4}$.

**Keywords · 关键词** robust hypothesis testing, additive summaries, partial rankings, error exponents, secure aggregation.

[Paper / 论文](https://fhyxzmkh.github.io/preprints/robust-rankings/) · [PDF](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings-v1.pdf) · [Lean 4](./the-bit-cost-of-robust-hypothesis-testing-additive-summaries-of-partial-rankings/anc/lean/) · [Proof index / 证明索引](./the-bit-cost-of-robust-hypothesis-testing-additive-summaries-of-partial-rankings/anc/lean/claims.tsv) · [BibTeX](https://fhyxzmkh.github.io/preprints/robust-rankings/robust-rankings.bib)

### [Information Loss in Byzantine-Robust Nearest-Neighbor Mixing](./information-loss-in-byzantine-robust-nearest-neighbor-mixing/)

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu · Preprint v1 · 2027-01-01

Nearest-neighbor mixing can erase directions needed for a matrix update even when the estimator knows which clients are honest. We characterize recovery for a fixed graph and measure the ambiguity of a particular release using the original Gram matrix.

**Keywords · 关键词** Byzantine robustness, nearest-neighbor mixing, matrix estimation, minimax risk, Muon.

[Paper / 论文](https://fhyxzmkh.github.io/preprints/nnm-polar/) · [PDF](https://fhyxzmkh.github.io/preprints/nnm-polar/nnm-polar-v1.pdf) · [Lean 4](./information-loss-in-byzantine-robust-nearest-neighbor-mixing/anc/formal/) · [Reproduction / 复现](./information-loss-in-byzantine-robust-nearest-neighbor-mixing/anc/README.md) · [BibTeX](https://fhyxzmkh.github.io/preprints/nnm-polar/citation.bib)

### [Collusion Raises the Round Complexity of Locally Private Selection](./collusion-raises-the-round-complexity-of-locally-private-selection/)

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu · Preprint v1 · 2026-12-31

A server can ask each user one private question and must keep the best candidate in a shortlist of two. How many times must it adapt the questions if some users coordinate their replies? At a critical level of collusion, even a server that keeps every assignment private needs more rounds to stay within a linear budget.

**Keywords · 关键词** local differential privacy, collusion, robust selection, round complexity, sample complexity.

[Paper / 论文](https://fhyxzmkh.github.io/preprints/collusion-round-complexity/) · [PDF](https://fhyxzmkh.github.io/preprints/collusion-round-complexity/collusion-round-complexity-v1.pdf) · [Lean 4](./collusion-raises-the-round-complexity-of-locally-private-selection/anc/lean/) · [Finite checks / 有限核验](./collusion-raises-the-round-complexity-of-locally-private-selection/anc/checks/) · [BibTeX](https://fhyxzmkh.github.io/preprints/collusion-round-complexity/collusion-round-complexity.bib)

### [Adaptive Linear Measurements for Gaussian Mean Estimation under Selective Reporting](./adaptive-linear-measurements-for-gaussian-mean-estimation-under-selective-reporting/)

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu · Preprint v1 · 2026-12-31

When reporting depends on the observed value, even an accurate average can be biased. We ask whether a larger pool of reports can compensate for a limited number of linear measurements. Fixed designs cannot improve on the leading cost of individual reads. Feedback helps by locating extreme observations or choosing how to weight groups of reports.

**Keywords · 关键词** Gaussian mean estimation, selective reporting, missing not at random (MNAR), adaptive sensing, linear measurements, minimax risk.

[Paper / 论文](https://fhyxzmkh.github.io/preprints/selective-reporting/) · [PDF](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting-v1.pdf) · [Lean 4](./adaptive-linear-measurements-for-gaussian-mean-estimation-under-selective-reporting/anc/lean/) · [Numerical checks / 数值核验](./adaptive-linear-measurements-for-gaussian-mean-estimation-under-selective-reporting/anc/computations/README.md) · [BibTeX](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting.bib)

### [Local Noise Can Reveal What Exact Sums Hide: The Cost of Association Privacy in Binary Aggregation](./local-noise-can-reveal-what-exact-sums-hide-the-cost-of-association-privacy-in-binary-aggregation/)

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu · Preprint v1 · 2026-12-30

Two datasets can have exactly the same counts for each attribute and very different numbers of people who have both attributes. We show how sums of locally randomized reports can reveal this difference. We quantify the cost of limiting that leakage and identify when allowing a small amount of leakage leads to much more accurate estimates.

**Keywords · 关键词** association privacy, local differential privacy (LDP), secure aggregation, randomized response, binary attributes, minimax risk.

[Paper / 论文](https://fhyxzmkh.github.io/preprints/association-privacy/) · [PDF](https://fhyxzmkh.github.io/preprints/association-privacy/association-privacy-v1.pdf) · [Lean 4](./local-noise-can-reveal-what-exact-sums-hide-the-cost-of-association-privacy-in-binary-aggregation/anc/proof-e2e/) · [Numerical checks / 数值核验](./local-noise-can-reveal-what-exact-sums-hide-the-cost-of-association-privacy-in-binary-aggregation/anc/computations/README.md) · [BibTeX](https://fhyxzmkh.github.io/preprints/association-privacy/association-privacy.bib)

### [The Value of Adaptivity in Querying a Matrix for Its Polar Factor](./the-value-of-adaptivity-in-querying-a-matrix-for-its-polar-factor/)

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu · Preprint v1 · 2026-12-29

The polar factor gives an optimal update direction under a spectral-norm constraint. We study how much of the optimal objective value a decision can retain from a limited number of scalar measurements. For large matrices with a quarter-circle singular value law, one round of feedback beats every fixed design. Attaining the best low-budget constant requires a growing number of batches.

**Keywords · 关键词** matrix polar decomposition, adaptive linear queries, matrix sketching, nuclear norm, rank-one measurements, Muon optimizer.

[Paper / 论文](https://fhyxzmkh.github.io/preprints/polar-query/) · [PDF](https://fhyxzmkh.github.io/preprints/polar-query/polar-query-v1.pdf) · [Lean 4](./the-value-of-adaptivity-in-querying-a-matrix-for-its-polar-factor/anc/lean/) · [Experiments / 实验](./the-value-of-adaptivity-in-querying-a-matrix-for-its-polar-factor/anc/REPRODUCE.md) · [BibTeX](https://fhyxzmkh.github.io/preprints/polar-query/polar-query.bib)

Each title opens a paper guide with the abstract, main results, assumptions, reproduction instructions and BibTeX.

点击论文标题可查看完整摘要、主要结论、适用条件、复现步骤和 BibTeX。
