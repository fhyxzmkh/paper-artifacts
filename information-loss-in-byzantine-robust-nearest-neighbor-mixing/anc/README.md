# Information Loss in Byzantine-Robust Nearest-Neighbor Mixing

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

Preprint v1, 1 January 2027

Run from the unzipped root. Use Python 3.11+, NumPy, SciPy with isotonic_regression, and Matplotlib. Keep the original bytes and line endings for files verified by hash. The supplied trials are historical logs. The material is intended for checking theorems, the reported numerical summaries and Fashion-MNIST trajectories. CIFAR training, raw training images and the original post hoc filter implementation are not bundled. The code and analyses include generative AI assistance as described in the manuscript. No language model runs inside the learning algorithms.

## Additional global mean and rational-circle checks

Run python audit/extra_mean.py at the root. This recreates analysis/extra_mean.csv from the archived neighborhood data and checks both integer ranks and least-squares residuals. Table 1 uses the before and after columns, where one denotes failure of the uniform recovery criterion. The script also groups the spectral bounds of Figure 1. Run python theory/check_spin_grid.py for the rational comparisons in Theorem 3. The Lean proof constructs distinct perturbations of those centers.

## Fast checks without data downloads

- Run python theory/verify_v2.py, python theory/check_trade.py, python theory/check_raw.py and python theory/check_six.py. From theory/ run python check_main.py and python isospectral.py.
- Run python audit/snapshot_rank.py, python audit/motivation.py and python audit/square_graph.py. The first reads 90 archived CIFAR trajectories. The others audit matched runs and construct new reports on the observed graphs. These new reports do not reconstruct the actual training matrices.
- Figures 1, 2 and 3 can be regenerated from paper/ with python spectrum_plot.py, python figure.py and python orbit.py, respectively. The second uses audit/paired.csv and audit/summary.csv. Error bars reflect five seed-level differences after post hoc selection.
- In analysis/spectral_verified.csv, compare gram_lo with verified, in fractions of unit loss. Count a separation when gram_lo minus verified exceeds 0.0001. The gain column compares two upper bounds and must not be used for that count. The skew column is a spectral lower bound. The rows share trajectories.

## Fashion-MNIST replay and independent verification

Set CIFAR_ROOT to the absolute path of a local data directory you have created. Run python src/fashion_data.py to download and verify the public Fashion-MNIST files. Alternatively place the standard four compressed files in its fashion subdirectory. The results include 60 unnormalized NNM trajectories. Running the scripts again can overwrite derived tables, so work on a copy. Linear algebra libraries can change numerical trajectories. Preserve verification assertions.

1. Run python audit/right_orbit.py. This checks partitions, batches, trajectories, mixed rows and singular spectra. 
2. To check the saved Gram witnesses independently run python audit/check_conditional.py. To repeat the search run python audit/conditional_inputs.py and python audit/conditional.py first.
3. Run python audit/spectral_inputs.py. It creates separate caches for the observable inputs and the reference reports, which are used in lower bounds and cross-checks. Use python audit/check_spectral.py for saved upper certificates. Use the --cross-check option to compare against reference residuals. To regenerate lower witnesses run python audit/skew.py.
4. To regenerate the candidate searches run python audit/spectral_upper.py and python audit/active_upper.py, then repeat the spectral check. The pointwise minimum includes the Gram fallback. Budget at least 500 MB local space for the full rerun. No claim of interval arithmetic is made.

## Lean checks

In formal/ use the toolchain and Mathlib commit pinned there. Run lake update, lake exe cache get, then python replay.py. If a matching dependency tree already exists, pass its packages directory to replay.py. The recorded run reused that cache. The script recompiles project modules from source and checks axiom dependencies. Basic, Upper and Medoid cover the abstract rate upper bounds. Collision, Lower, Moments and Decoder cover the abstract cluster model and finitely randomized lower bound. Residual, Trade, Stable, Graph, Conditional and Spectrum cover selected algebraic steps. The additional modules in formal/Scope.md cover the Gram observation equivalence, Sion minimax reduction, probability reweighting, the boundary case of spectral filling, a singular-frame trace inequality and a combined payoff certificate. For Theorem 8, see graph_recovery and graph_separation. The alternative proof in formal/Scope.md explains the strict-comparison interface and equality of column Gram matrices for all common linear combinations. For Theorem 10, see NNM.conditional_value in formal/ConditionalValue.lean. It proves the full-domain optimum, a guaranteeing action and a matching uniform two-point law in a finite-dimensional real row model under normalization and the stated width condition. UniformRate.lean checks the simultaneous moment lower bounds for square reports, nuclear loss and Frobenius selection with repetitions allowed. StrictRate.lean covers the untied version. For Theorems 2 and 3 see the declaration map in formal/Scope.md. The strict construction uses rational circle coordinates. Run python theory/check_spin_grid.py to reproduce its exact center comparisons. ConcreteSpectral.lean checks the action guarantee of Proposition 11 given compatible inputs. See Scope.md for exact assumptions and remaining analytic steps. Numerical results are floating-point checks.
