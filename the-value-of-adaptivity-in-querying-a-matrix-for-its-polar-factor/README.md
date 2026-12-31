# The Value of Adaptivity in Querying a Matrix for Its Polar Factor

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

[Preprint v1](https://fhyxzmkh.github.io/preprints/polar-query/) · [PDF](https://fhyxzmkh.github.io/preprints/polar-query/polar-query-v1.pdf) · [BibTeX](https://fhyxzmkh.github.io/preprints/polar-query/polar-query.bib) · [v1 snapshot](https://github.com/fhyxzmkh/paper-artifacts/tree/polar-query-v1/the-value-of-adaptivity-in-querying-a-matrix-for-its-polar-factor) · [Supplement ZIP](https://fhyxzmkh.github.io/preprints/polar-query/supplement-v1.zip)

## Abstract

The polar factor of a matrix gives the best update direction under a spectral-norm constraint, as in the Muon optimizer. We study how well this direction can be chosen from a limited budget of exact scalar linear measurements, and how many rounds of adaptivity are needed. Performance is the worst-case expected fraction of the nuclear norm that a decision retains, over large square matrices whose normalized singular values approach the quarter-circle law.

The best fixed scheme retains the square root of the fraction measured, and one round of feedback improves on it for every measured fraction 0 < u < 1. At low budgets, unlimited feedback raises the leading constant by about 18%. The optimal low-budget constant is attainable if and only if the batch allowance diverges as the budget fraction tends to zero. The converse rests on a new obstruction, by which a Gaussian batch with nonvanishing energy cannot leave the posterior mean close to a scaled orthogonal matrix.

Near full access, two batches already attain the optimal first-order regret of row queries, which is about 57% below that of fixed schemes. For 0.99 ≤ u < 1, two batches of nonorthogonal rank-one probes beat mutually orthogonal rank-one probes even with unlimited feedback. We formalize the finite-batch converse in Lean 4 for scalar policies with zero padding.

## Main Results

- **Fixed versus adaptive queries ([Theorem 1](https://fhyxzmkh.github.io/preprints/polar-query/polar-query-v1.pdf#page=5)).** At measured fraction $u$, the best fixed design retains a fraction $\sqrt{u}$ of the nuclear norm. Two batches strictly improve this value for every $0<u<1$.
- **Low budgets ([Theorem 3](https://fhyxzmkh.github.io/preprints/polar-query/polar-query-v1.pdf#page=8)).** The optimal leading constant multiplying $\sqrt{u}$ rises from $1$ to $3\pi/8$ with unrestricted feedback. Attaining the larger constant is possible if and only if the batch allowance diverges as $u$ tends to zero.
- **Near full access ([Theorem 5](https://fhyxzmkh.github.io/preprints/polar-query/polar-query-v1.pdf#page=10)).** For row queries in a fixed basis, two batches attain the optimal first-order regret coefficient of about 0.214, compared with 0.5 for fixed designs.
- **Rank-one queries ([Theorem 6](https://fhyxzmkh.github.io/preprints/polar-query/polar-query-v1.pdf#page=12)).** For $0.99\le u<1$, a two-batch design using nonorthogonal rank-one probes outperforms even fully adaptive designs restricted to mutually orthogonal rank-one probes.

## Keywords

matrix polar decomposition, adaptive linear queries, matrix sketching, nuclear norm, rank-one measurements, Muon optimizer, batch complexity, spectral norm, quarter-circle law.

## Scope and Limitations

The guarantees concern large square matrices whose normalized singular values approach the quarter-circle law. A measurement returns one exact scalar. The low-budget and near-full-access limits are taken after the dimension and spectral limits.

The performance criterion measures the expected fraction of the nuclear norm retained by a decision. The 18% gain in the abstract concerns that criterion's low-budget leading constant. It does not predict a speedup in training with Muon. See [Section 3](https://fhyxzmkh.github.io/preprints/polar-query/polar-query-v1.pdf#page=3) and [Section 9](https://fhyxzmkh.github.io/preprints/polar-query/polar-query-v1.pdf#page=15).

## Reproducing version 1

The [anc](anc/) directory preserves all 107 files in the original supplement, published on 29 December 2026. The repository tag for this snapshot is `polar-query-v1`.

| Material | Where to start |
| --- | --- |
| Lean 4 proofs | [Scope, dependencies and replay](anc/lean/README.md) · [Batch necessity](anc/lean/BatchNecessity.lean) · [Verification log](anc/lean/lean-results.txt) |
| Synthetic experiments | [Setup, seeds and regeneration](anc/REPRODUCE.md) · [Trial losses](anc/trials.csv) · [Paired summaries](anc/summary.csv) · [Two-batch results](anc/two_batch.csv) |
| Integrity checks | [SHA-256 checksums](SHA256SUMS) for the original files |

The 91 Lean modules include the finite-batch converse for padded scalar policies and selected auxiliary results. Appendix H of the [paper](https://fhyxzmkh.github.io/preprints/polar-query/polar-query-v1.pdf) explains the scope of formal verification.

For a quick numerical check, install the dependencies listed in [REPRODUCE.md](anc/REPRODUCE.md) and run the following from this paper’s directory in a clean working copy.

```sh
cd anc
python -B bounds.py
python -B check_geometry.py
python -B summarize.py
```

The last command regenerates the paired summaries and figure. For a complete rerun, follow the experiment instructions above. Regeneration overwrites the corresponding CSV files. To verify the original files on Linux, run `sha256sum -c SHA256SUMS` from this paper’s directory before regeneration.

## Citation

~~~bibtex
@misc{ma2026polarquery,
  title = {The Value of Adaptivity in Querying a Matrix for Its Polar Factor},
  author = {Ma, Kehan and Liu, Ya and Li, Jiefu and Li, Yongchao and Liu, Xianbei and Qu, Bo},
  year = {2026},
  note = {Preprint, version 1},
  url = {https://fhyxzmkh.github.io/preprints/polar-query/}
}
~~~

## 中文说明

本目录对应 2026 年 12 月 29 日公开的预印本 v1。请先看[实验复现说明](anc/REPRODUCE.md)和 [Lean 证明指南](anc/lean/README.md)。附录 H 说明了机器证明涉及的具体结论。重新运行实验会覆盖相应的结果文件，建议使用单独的工作副本。
