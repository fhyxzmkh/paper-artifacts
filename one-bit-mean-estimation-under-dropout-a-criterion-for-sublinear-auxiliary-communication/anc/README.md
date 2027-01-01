# One-Bit Mean Estimation under Dropout
## A Criterion for Sublinear Auxiliary Communication

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu

This companion to Appendix B contains Lean 4 proofs, an axiom dependency log and exact arithmetic checks. The module names below identify mathematical statements and their assumptions. Formal names use the Dropout namespace. The Lean library includes supporting calculations and alternative formulations of the estimates.

## Reproducing the computations

Use Python 3.10 or newer, with assertions enabled. The checks use only the Python standard library. Run in the extracted directory.

~~~text
python -B numerics/check_rank_choice.py
python -B numerics/check_rank_transfer.py
python -B checks/midpoint_swap.py
~~~

- The rank check evaluates the coverage, the sign-dependent lower bound and the first and second moment estimates on 16,233 configurations. For each count it uses the least favorable endpoint allowed by the selected cell. The diagnostic "old bound failures" refers to the control that always repeats the largest rank, with no adjustment for sparse windows.
- The reference check compares the two integrals of the same nonlinear error function on seven layouts of 32 thresholds, using widths 8 and 16 and three settings of a second count. The 21 exact comparisons include 18 nonzero integrals. The auxiliary counts of sparse and negative windows include repetitions.
- The exchange check covers 69,048 local transitions and 8,778 sorted cutoff vectors. The largest ratio to the upper bound is 6/7.

Both rank scripts import helpers from checks/multiscale.py. That module also contains independent tests for the tree and finite differences. The sign-dependent reference calculation is in numerics/check_rank_transfer.py.

## Lean environment

Use Lean 4.37.0, the Mathlib commit in formal/lakefile.toml, Git, elan and PowerShell 7. In formal/ run the following commands to prepare the dependencies and check the modules in order. The first two commands require network access and ample disk space for Mathlib.

~~~powershell
lake update
lake exe cache get
./Verify.ps1
~~~

If the dependencies already exist, pass their Lake packages directory with -PackageDir. The script checks the Mathlib revision, compiles the modules with warnings treated as errors, and extracts the output of #print axioms for the theorem declarations. It writes formal/axioms.txt on success. The distributed log records 446 theorems across 56 modules, including auxiliary results. The only reported axioms are propext, Classical.choice and Quot.sound. File hashes refer to the exact archived bytes, including line endings.

## Reading the proofs

| Paper | Lean modules and scope |
|---|---|
| Section 2 | Criterion gives the asymptotic implication from a large-dropout obstruction and a vanishing-dropout construction. |
| Section 3 | WindowGeometry checks coverage under translation and the numerical implications of the two outer-quarter bounds, concentration and the sampling variance. Fluctuation and Scales contain supporting finite calculations. |
| Section 4.1 | LevelDraw and AdjacentDraw expand the independent level draws and adjacent-cell law. Count proves the derivative identity. |
| Section 4.2 | LevelMixture.rank_support, signed_rank_sum, truncated_dom and signed_rank_target verify the sign-dependent rule with zero-based ranks and centered targets. The last declaration uses the mean of the occupied centers, the bounds by their extremes and the conditional cell constraints. |
| Sections 4.3 and 4.4 | CountPosterior and CountBayes treat the positive count events and posterior weights. ResidualTest.mass_min and ResidualMean.step_sum operate on the two count tables. FullProjection.explicit_residual proves the explicit constant under the supplied sampling law and first moment bound. |
| Section 4.5 | RiskTransfer.signed_bias treats the inner expectation over protocol randomness. PhysicalInput.physical_shared proves the integral and scale estimate under the common physical error representation, absolute mass and tree bounds. |
| Section 4.6 | LocalCertificate combines the moment and signal hypotheses. FrameBridge.frame_information proves a conditional information and length lower bound using exponential moments for the same physical channel. WordChannel.linear_length treats the empty string and arbitrary binary strings. |
| Section 5 | GridPhase.grid_bias uses the uniform random phase and Exchange. GridPhase.midpoint_risk derives a risk bound from the stated moment estimates. |

The library provides two routes through the count calculation. For a realized window the right-neighbor implementation assigns the contribution z times gamma to the uniform branch on sparse windows. The paper assigns it to the adjacent-level branch for every nonempty window. Each choice contributes the same signed count mass because its selection event has probability p_r and its weight includes 1/p_r. The count law is unchanged. The four rank declarations above address the paper's choice directly. The earlier modules use an explicit sparse error budget. Setting this error allowance to zero and the smoothing parameter to the square root of the minimum width recovers sufficient numerical conditions for the sign-dependent argument.

The article gives the geometric and probabilistic arguments relating the protocol to these formal hypotheses, and proves the information bound via Pinsker's inequality. The formal results above specify the scope of the machine checks.
