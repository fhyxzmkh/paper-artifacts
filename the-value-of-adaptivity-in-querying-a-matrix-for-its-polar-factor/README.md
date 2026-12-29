# The Value of Adaptivity in Querying a Matrix for Its Polar Factor

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

[Preprint v1](https://fhyxzmkh.github.io/preprints/polar-query/) · [PDF](https://fhyxzmkh.github.io/preprints/polar-query/polar-query-v1.pdf) · [BibTeX](https://fhyxzmkh.github.io/preprints/polar-query/polar-query.bib) · [Original supplement](https://fhyxzmkh.github.io/preprints/polar-query/supplement-v1.zip)

The paper studies how adaptive linear measurements improve the choice of a polar factor under a fixed scalar query budget. It characterizes the batch complexity at low budgets and compares row queries and rank-one probes near full access.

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

## 中文说明

本目录对应 2026 年 12 月 29 日公开的预印本 v1。请先看[实验复现说明](anc/REPRODUCE.md)和 [Lean 证明指南](anc/lean/README.md)。附录 H 说明了机器证明涉及的具体结论。重新运行实验会覆盖相应的结果文件，建议使用单独的工作副本。
