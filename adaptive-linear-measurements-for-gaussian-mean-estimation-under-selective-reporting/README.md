# Adaptive Linear Measurements for Gaussian Mean Estimation under Selective Reporting

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

[Preprint v1](https://fhyxzmkh.github.io/preprints/selective-reporting/) · [PDF](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting-v1.pdf) · [BibTeX](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting.bib) · [v1 snapshot](https://github.com/fhyxzmkh/paper-artifacts/tree/selective-reporting-v1/adaptive-linear-measurements-for-gaussian-mean-estimation-under-selective-reporting) · [Supplement ZIP](https://fhyxzmkh.github.io/preprints/selective-reporting/supplement-v1.zip)

## Abstract

When the chance that a value is reported depends on the value, even a precise average of reports can leave the population mean ambiguous. Analyses of selective reporting usually assume that each report is read individually. We ask how many exact linear measurements of a stored sample are needed to estimate a Gaussian mean when the density of reports stays within a known factor of the population density.

We compare fixed designs with designs that choose each batch of measurements after seeing earlier answers. For fixed designs, a larger pool of reports does not lower the leading cost below the sample size needed with individual access, and an optimal design must place almost all its weight on nearly individual reads. With feedback and a modest surplus of reports, we determine the order of the optimal budget for every number of batches. Asymptotically, two batches save a factor nearly quadratic in the inverse relative accuracy.

Feedback also helps when no single report may be recovered exactly. With one million reports, density ratios within 1.5 percent of one and leverage at most one half, two batches reach worst-case squared error 0.000129 with 2,900 measurements, while every fixed design needs more than 5,800.

## Main Results

- **Fixed measurements ([Theorem 1](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting-v1.pdf#page=5) and [Proposition 4](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting-v1.pdf#page=8)).** Even with arbitrarily many reports, the minimum fixed budget is asymptotic to the sample size needed with individual access. Nearly optimal designs must concentrate almost all their leverage on coordinates with leverage approaching one. This condition concerns the span of the queries. The rows themselves can be dense.
- **Feedback ([Theorem 1](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting-v1.pdf#page=5) and [Theorem 3](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting-v1.pdf#page=7)).** Let $u=\operatorname{arctanh}(\epsilon)/\delta$, where $\epsilon$ is the density band width parameter and $\delta$ is the target root mean squared error. With a fixed fractional surplus of reports, two batches reduce the budget by a factor of order $u^2/\log u$ and full feedback by a factor of order $u^2$ as $u$ grows.
- **A leverage cap ([Theorem 2](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting-v1.pdf#page=5)).** At the million-report setting in the abstract, the first batch measures contrasts. The second batch uses a single weighted sum. [Appendix H](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting-v1.pdf#page=48) proves a separate twofold comparison with 24-bit randomized storage, Gaussian readout noise and 12-bit answers.
- **Finite budgets ([Theorem 6](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting-v1.pdf#page=12)).** With at least one million reports and $\epsilon=1/2$, two batches need less than 80% of the optimal fixed budget throughout the mean squared error range $[0.01736,0.02144]$ for unrestricted linear queries.

## Keywords

Gaussian mean estimation, selective reporting, missing not at random (MNAR), adaptive sensing, linear measurements, minimax risk, feedback rounds, leverage scores, query complexity.

## Scope and Limitations

The population is Gaussian with known unit variance. The budget counts scalar answers on the same stored sample. A query may touch many reports, so a smaller budget need not reduce communication or data access. The high-accuracy search uses unrestricted measurements. Whether savings grow with accuracy under the leverage cap for the full density band remains open.

[Sections 9–10](https://fhyxzmkh.github.io/preprints/selective-reporting/selective-reporting-v1.pdf#page=14) explain why threshold counts can be cheaper and why a worst-case gain can coexist with worse performance under unbiased reporting. The leverage cap alone gives no privacy guarantee.

## Reproducing version 1

| Material | Start here |
| --- | --- |
| Lean 4 development | [Build instructions](anc/lean/README.md) · [Statement index](anc/lean/STATEMENTS.md) · [Recorded axioms](anc/lean/recorded-axioms.txt) |
| Finite comparisons | [Numerical instructions](anc/computations/README.md) · [Table 2](anc/computations/table2.csv) · [Table 3](anc/computations/table3.csv) |
| Integrity | [SHA-256 digests](SHA256SUMS) of the files under [anc](anc/) |

The archive on the paper page contains the same files under `anc/`. Appendix J distinguishes the six numbered results and the exact-input 12-bit comparison from the additional calculations in Appendices G–I. The numerical checks rely on the analytical reductions in the paper.

Run the numerical checks from this paper's directory with Python 3.10 or later and NumPy. The second command recomputes the interval certificates for all 45 rows of Table 2.

~~~sh
python -B anc/computations/verify.py
python -B anc/computations/verify.py --full --workers 4
~~~

## Citation

~~~bibtex
@misc{ma2026selectivereporting,
  title = {Adaptive Linear Measurements for {Gaussian} Mean Estimation under Selective Reporting},
  author = {Ma, Kehan and Liu, Ya and Li, Jiefu and Li, Yongchao and Liu, Xianbei and Qu, Bo},
  year = {2026},
  note = {Preprint, version 1},
  url = {https://fhyxzmkh.github.io/preprints/selective-reporting/}
}
~~~
