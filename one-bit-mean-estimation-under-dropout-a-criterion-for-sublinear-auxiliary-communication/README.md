# One-Bit Mean Estimation under Dropout: A Criterion for Sublinear Auxiliary Communication

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

[Preprint v1](https://fhyxzmkh.github.io/preprints/onebit-dropout/) · [PDF](https://fhyxzmkh.github.io/preprints/onebit-dropout/onebit-dropout-v1.pdf) · [BibTeX](onebit-dropout.bib) · [Supplement ZIP](https://fhyxzmkh.github.io/preprints/onebit-dropout/supplement-v1.zip) · [LaTeX source](https://fhyxzmkh.github.io/preprints/onebit-dropout/onebit-dropout-source-v1.zip) · [v1 snapshot](https://github.com/fhyxzmkh/paper-artifacts/tree/onebit-dropout-v1/one-bit-mean-estimation-under-dropout-a-criterion-for-sublinear-auxiliary-communication)

## Abstract

A server estimates the mean of the clients who respond after each client has received one threshold per coordinate. It knows the thresholds, the identities of the respondents and the number of positive comparisons in each coordinate. We characterize the additional communication needed to achieve two guarantees on every input. With $s$ respondents, we bound the average squared error by a constant times $s^{-2}+D/s$, where $D$ is the mean pairwise distance averaged over coordinates. The average absolute bias must be $o(1/s)$. As $s$ grows, the worst-case expected length of an auxiliary message can be sublinear in the dimension if and only if the dropout fraction tends to zero. In that regime, a midpoint estimator uses the counts alone. At any fixed positive dropout rate, we prove a linear lower bound on conditional mutual information, even for a joint encoder with access to the entire input. One aggregate parity per coordinate suffices for exact unbiasedness at the stated risk rate. We verify key steps of the converse and the midpoint bias bound in Lean 4.

## Results and scope

The server knows the survivor set, all thresholds and the number of positive comparisons in each coordinate. The length budget covers one extra binary string. Its encoder can read the full matrix of surviving inputs and encode all coordinates jointly.

- **Dropout criterion.** [Theorem 1](https://fhyxzmkh.github.io/preprints/onebit-dropout/onebit-dropout-v1.pdf#page=3) characterizes when the worst-case expected auxiliary length can be sublinear in the dimension. The error requirement combines a dispersion-dependent risk bound with a small average absolute bias.
- **Joint information.** [Theorem 2](https://fhyxzmkh.github.io/preprints/onebit-dropout/onebit-dropout-v1.pdf#page=3) gives a finite-sample bias threshold for a fixed positive lower bound on the dropout fraction. The conditional information and expected length bounds hold for the same fixed survivor set and input law.
- **Estimators.** [Section 5](https://fhyxzmkh.github.io/preprints/onebit-dropout/onebit-dropout-v1.pdf#page=11) bounds the bias of the midpoint from aggregate counts. [Sections 8 and 9](https://fhyxzmkh.github.io/preprints/onebit-dropout/onebit-dropout-v1.pdf#page=16) establish exact unbiasedness and the risk guarantee with one aggregate parity per coordinate.

## Reproduction

The [ancillary directory](anc/) contains the 65 files in the published supplement. From this paper's directory run `sha256sum -c SHA256SUMS` to verify the archived bytes. See the [reproduction guide](anc/README.md) for dependencies, expected output and the map from the paper to the Lean library.

### Formal statements

[Appendix B](https://fhyxzmkh.github.io/preprints/onebit-dropout/onebit-dropout-v1.pdf#page=25) describes the scope of the formal verification. The [dependency audit](anc/formal/axioms.txt) covers 446 theorem declarations across 56 modules with Lean 4.37.0. The source files use the `Dropout` namespace.

| Result | Module | Representative declarations |
| --- | --- | --- |
| Random phase and midpoint bias | [GridPhase](anc/formal/GridPhase.lean) | `grid_bias`, `midpoint_risk` |
| Translated windows and dropout | [WindowGeometry](anc/formal/WindowGeometry.lean) | `windowSize_first`, `fluctuation_floor` |
| Rank chosen by the sign of the imbalance | [LevelMixture](anc/formal/LevelMixture.lean) | `rank_support`, `signed_rank_target` |
| Count projection and scale average | [FullProjection](anc/formal/FullProjection.lean) | `realized_condExp`, `explicit_residual` |
| Shared physical error across widths | [PhysicalInput](anc/formal/PhysicalInput.lean) | `physical_shared` |
| Conditional information under the signal and channel hypotheses | [FrameBridge](anc/formal/FrameBridge.lean) | `frame_information` |

### Exact arithmetic

Run these commands from this paper's directory using Python 3.10 or newer.

```sh
python -B anc/numerics/check_rank_choice.py
python -B anc/numerics/check_rank_transfer.py
python -B anc/checks/midpoint_swap.py
```

The scripts check 16,233 window configurations, 21 shared-error comparisons, 69,048 local midpoint transitions and 8,778 sorted cutoff vectors.
