# Local Noise Can Reveal What Exact Sums Hide: The Cost of Association Privacy in Binary Aggregation

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

[Preprint v1](https://fhyxzmkh.github.io/preprints/association-privacy/) · [PDF](https://fhyxzmkh.github.io/preprints/association-privacy/association-privacy-v1.pdf) · [BibTeX](https://fhyxzmkh.github.io/preprints/association-privacy/association-privacy.bib) · [Supplement ZIP](https://fhyxzmkh.github.io/preprints/association-privacy/supplement-v1.zip)

Two populations can have the same number of users of each feature and different numbers who use both. This paper asks how much of that difference can be inferred from sums of locally randomized reports, and what it costs to hide it.

## Reproducing version 1

The [anc](anc/) directory contains the 939 files distributed with the preprint on 30 December 2026. The version tag is [association-privacy-v1](https://github.com/fhyxzmkh/paper-artifacts/tree/association-privacy-v1/local-noise-can-reveal-what-exact-sums-hide-the-cost-of-association-privacy-in-binary-aggregation).

| Result | Where to start |
| --- | --- |
| Two-user example | [Exact numerical calculation](anc/computations/two_bit.py) · [Lean proof](anc/proof-e2e/TwoBit.lean) |
| Minimax rates | [Sign-sum formulation](anc/proof-e2e/SignedRates.lean) · [Core theorems](anc/positive-core/RatesCore.lean) |
| Table 2 | [Six formal comparisons](anc/proof-e2e/TableComparison.lean) · [Numerical checks](anc/computations/check.py) |
| Formal verification | [Build instructions](anc/README.md) · [Proof index](anc/proof-e2e/claims.tsv) · [Scope and logs](anc/proof-e2e/README.md) |
| Reproducibility | [Numerical setup](anc/computations/README.md) · [File checksums](SHA256SUMS) |

Use Python 3.12 with NumPy and SciPy for the numerical checks. Run these commands from this paper's directory in a clean checkout.

~~~sh
cd anc
python -B verify.py
cd computations
python -B two_bit.py
python -B check.py
~~~

The formal proofs use Lean 4.37.0. Appendix G of the [paper](https://fhyxzmkh.github.io/preprints/association-privacy/association-privacy-v1.pdf) describes the verification scope. The [supplement](https://fhyxzmkh.github.io/preprints/association-privacy/supplement-v1.zip) can be extracted under a short path on Windows.
