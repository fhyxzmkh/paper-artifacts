# Adaptive Linear Measurements for Gaussian Mean Estimation under Selective Reporting

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

[Preprint v1](https://fhyxzmkh.github.io/preprints/selective-reporting/) · [PDF](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting-v1.pdf) · [BibTeX](selective-reporting.bib) · [v1 snapshot](https://github.com/fhyxzmkh/paper-artifacts/tree/selective-reporting-v1/adaptive-linear-measurements-for-gaussian-mean-estimation-under-selective-reporting) · [Supplement ZIP](https://fhyxzmkh.github.io/preprints/selective-reporting/supplement-v1.zip)

We study how many linear measurements of the same sample are needed to estimate a Gaussian population mean under selective reporting. Even with arbitrarily many reports, fixed linear measurements have the same leading cost as individual observations. Feedback lets a design concentrate its later measurements on groups that are likely to contain extreme reports.

## Reproducing version 1

| Material | Start here |
| --- | --- |
| Lean 4 development | [Build instructions](anc/lean/README.md) · [Statement index](anc/lean/STATEMENTS.md) · [Recorded axioms](anc/lean/recorded-axioms.txt) |
| Finite comparisons | [Numerical instructions](anc/computations/README.md) · [Table 2](anc/computations/table2.csv) · [Table 3](anc/computations/table3.csv) |
| Integrity | [SHA-256 digests](SHA256SUMS) of the files under [anc](anc/) |

The archive on the paper page contains the same files under `anc/`. Appendix J distinguishes the six numbered results and the exact-input 12-bit comparison from the additional calculations in Appendices G–I. The numerical checks rely on the analytical reductions in the paper.
