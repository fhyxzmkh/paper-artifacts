# Local Noise Can Reveal What Exact Sums Hide: The Cost of Association Privacy in Binary Aggregation

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

[Preprint v1](https://fhyxzmkh.github.io/preprints/association-privacy/) · [PDF](https://fhyxzmkh.github.io/preprints/association-privacy/association-privacy-v1.pdf) · [BibTeX](https://fhyxzmkh.github.io/preprints/association-privacy/association-privacy.bib) · [v1 snapshot](https://github.com/fhyxzmkh/paper-artifacts/tree/association-privacy-v1/local-noise-can-reveal-what-exact-sums-hide-the-cost-of-association-privacy-in-binary-aggregation) · [Supplement ZIP](https://fhyxzmkh.github.io/preprints/association-privacy/supplement-v1.zip)

## Abstract

Exact counts of binary attributes need not reveal how often those attributes occur together. We show that randomizing user reports before secure aggregation can reveal information about this overlap. Two populations with identical attribute counts can be distinguished from their noisy sums, and for a standard mechanism under local differential privacy (LDP) the distinguishing advantage persists as the population grows. A fixed LDP budget alone does not make this leakage vanish.

We determine the minimax cost of limiting it when users independently apply the same calibrated binary channel under a fixed pure LDP budget for the entire record. We establish the rate for coordinatewise decoders and, under a face mixture condition on the output law, for joint decoders. Polynomially small leakage increases the optimal mean squared error by at most a constant factor, whereas exact hiding forces independent randomized response across attributes and can be far more expensive. The proofs show that small leakage forces the low-order moments of a report to match those of independent signs, and that matching two successive orders can have the same asymptotic cost.

For 256 attributes, 65,536 users and a pure LDP budget of 4, our reports have certified leakage below 10<sup>−12</sup> and mean squared error at most 0.0026, while under the same budget every calibrated binary channel with exact hiding has error at least 0.0175. The main risk bounds are verified in Lean 4.

## Main Results

- **Detectable associations ([Proposition 3](https://fhyxzmkh.github.io/preprints/association-privacy/association-privacy-v1.pdf#page=8)).** For the hypercube mechanism, populations with identical marginal counts can remain distinguishable from their noisy sums even as the population grows.
- **Cost of a leakage tolerance ([Theorem 1](https://fhyxzmkh.github.io/preprints/association-privacy/association-privacy-v1.pdf#page=5)).** For $n$ users and $T$ attributes under the assumptions below, allowing leakage $n^{-a}$ for any fixed $a>0$ gives minimax mean squared error of order $\min\{1,T/n\}$. Exact hiding gives order $\min\{1,T^2/n\}$.
- **Exact hiding ([Proposition 8](https://fhyxzmkh.github.io/preprints/association-privacy/association-privacy-v1.pdf#page=12)).** With at least two users, a calibrated channel hides associations exactly if and only if it uses independent randomized response across coordinates. The optimal gains for worst-coordinate estimation are equal.

## Keywords

association privacy, local differential privacy (LDP), secure aggregation, randomized response, binary attributes, minimax risk, attribute co-occurrence, moment matching, total variation distance.

## Scope and Limitations

Leakage is the largest total variation distance between the laws of the released sums for two populations with identical attribute counts. The populations may differ in every row. Local differential privacy controls changes to a single user's record, so it addresses a different comparison.

Users independently apply a common calibrated binary channel with a fixed pure privacy budget for the entire record. For positive leakage tolerances the rate above applies to coordinatewise decoders and, under the paper's face mixture condition, to joint decoders. Exact hiding needs no such extra condition. See the [model](https://fhyxzmkh.github.io/preprints/association-privacy/association-privacy-v1.pdf#page=4) and [discussion](https://fhyxzmkh.github.io/preprints/association-privacy/association-privacy-v1.pdf#page=15).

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

## Citation

~~~bibtex
@misc{ma2026associationprivacy,
  title = {Local Noise Can Reveal What Exact Sums Hide: The Cost of Association Privacy in Binary Aggregation},
  author = {Ma, Kehan and Liu, Ya and Li, Jiefu and Li, Yongchao and Liu, Xianbei and Qu, Bo},
  year = {2026},
  note = {Preprint, version 1},
  url = {https://fhyxzmkh.github.io/preprints/association-privacy/}
}
~~~
