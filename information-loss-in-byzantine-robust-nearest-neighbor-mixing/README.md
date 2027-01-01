# Information Loss in Byzantine-Robust Nearest-Neighbor Mixing

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

[Preprint v1](https://fhyxzmkh.github.io/preprints/nnm-polar/) · [PDF](https://fhyxzmkh.github.io/preprints/nnm-polar/nnm-polar-v1.pdf) · [BibTeX](https://fhyxzmkh.github.io/preprints/nnm-polar/citation.bib) · [Supplement ZIP](https://fhyxzmkh.github.io/preprints/nnm-polar/verification.zip) · [LaTeX source](https://fhyxzmkh.github.io/preprints/nnm-polar/source.zip)

## Abstract

Nearest-neighbor mixing replaces each client report by a local average before robust aggregation. For matrix reports, this step can erase a direction needed for the optimal update even when the estimator knows which clients are honest. With Frobenius neighborhoods and nuclear-norm error, the optimal first-moment and squared-error coefficients increase by factors of order $\sqrt p$ and $p$ relative to raw reports, where $p$ is the smaller matrix dimension. We construct distinct full-rank reports with identical singular values and strict neighborhood cutoffs that give the same averages in two populations requiring different updates. For a fixed strict graph with at least three honest clients, the row space of the averaging matrix determines whether the honest mean is always recoverable. When recovery fails, the worst relative action loss can approach one as the dimension grows. For a given release with Gram data, we derive an exact minimax formula in sufficiently wide dimensions. Of 900 training snapshots with four corrupt clients, 710 failed the recovery criterion even after disclosure of the global mean. We verify the main matrix constructions and the conditional value formula in Lean 4.

## Results and scope

- **Theorem 1.** Switching from the loss norm to another Schatten norm for neighbor selection incurs a dimension-dependent cost. [StrictRate.lean](anc/formal/StrictRate.lean) covers nuclear loss after Frobenius selection for square reports with untied distances.
- **Theorems 2 and 3.** [IsoExact.lean](anc/formal/IsoExact.lean) gives the exact loss on an equal-spectrum pair. [StrictIso.lean](anc/formal/StrictIso.lean) constructs distinct full-rank reports with a uniform cutoff gap.
- **Theorems 8 and 10.** [GraphSeparation.lean](anc/formal/GraphSeparation.lean) treats worst cases on a fixed graph. [ConditionalValue.lean](anc/formal/ConditionalValue.lean) gives the value at a particular release under the width condition.
- **Proposition 11.** [ConcreteSpectral.lean](anc/formal/ConcreteSpectral.lean) checks a payoff guarantee using additional spectral observations.

The [verification map](anc/formal/Scope.md) details the assumptions and proof coverage. The [Lean 4 audit](anc/formal/audit.txt) lists 312 declarations across 101 source modules. Numerical certificates are checked separately.

## Reproduction

The [anc directory](anc/) contains the contents of the preprint supplement. The [reproduction guide](anc/README.md) covers dependencies, data and replay commands. From this paper directory, run the following in a fresh checkout.

```sh
sha256sum -c SHA256SUMS
cd anc
python theory/check_spin_grid.py
python audit/extra_mean.py
```

The second Python script checks Table 1 against the archived training records. On the 900 snapshots with four corrupt clients, 710 graphs still failed the uniform recovery test after appending the global mean. This graph test concerns exact recovery across compatible reports. It does not measure accuracy loss. The 510 training records in [results](anc/results/) have a separate [manifest](anc/analysis/manifest.sha256).

For the formal proofs, run the following from this paper directory with the pinned Lean toolchain.

```sh
cd anc/formal
lake update
lake exe cache get
python replay.py
```

## Citation

```bibtex
@misc{ma2027nnmpolar,
  title = {Information Loss in {Byzantine}-Robust Nearest-Neighbor Mixing},
  author = {Kehan Ma and Ya Liu and Jiefu Li and Yongchao Li and Xianbei Liu and Bo Qu},
  year = {2027},
  month = jan,
  note = {Preprint, version 1},
  url = {https://fhyxzmkh.github.io/preprints/nnm-polar/}
}
```
