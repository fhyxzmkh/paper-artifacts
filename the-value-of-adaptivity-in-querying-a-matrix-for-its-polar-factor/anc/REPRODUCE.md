# The Value of Adaptivity in Querying a Matrix for Its Polar Factor

All experiments are synthetic CPU diagnostics. No reports, gradients, external data, network or graphics accelerator are used. Work in a fresh extraction. Use Python 3.11 with NumPy, SciPy and Matplotlib. The tested versions were 2.4.6, 1.17.1 and 3.11.2 respectively. Other BLAS implementations and SVD tie choices can change individual values. Run with assertions enabled.

## Quick verification

Run these commands in the extracted folder.

    python -B bounds.py
    python -B check_geometry.py
    python -B summarize.py

The first script checks the trigonometric inequalities for the rank-one separation and the limiting integral. It uses rational bounds for the cutoff calculation. The second checks the finite-dimensional descent calculation in the stability proof and tests the curved midpoint inequality on dense and structured spaces. These diagnostics do not prove convergence. The last script reads trials.csv and regenerates summary.csv, finite_rows.tex and comparison.pdf.

## Regeneration

    python -B diagnostics.py
    python -B summarize.py

The first command overwrites trials.csv in the working directory of the scripts. Its seed is 428719. It simulates the observation rules on the same matrix within each draw. The dense simulator may compute a full product to supply the requested entries. The reported cost counts the returned scalars. For the paired rules only the signed combination of the two selected cross entries is used. The offset identity is checked separately. The simulation does not benchmark speed.

Each of the 80 independent Gaussian draws supplies the singular frames for three targets with different spectra, giving 240 targets in total. Each target yields three rules at quarter budget and six rules at each of two small missing fractions. There are 3,600 rows. The quarter policy uses a finite sequential variant. The fixed masks use polar decoding, without the more expensive convex programs that establish transfer for general spaces.

In summary.csv, den equal to 0 denotes a quarter budget. Otherwise the missing fraction is the reciprocal of den squared. The column regret is mean per-input loss. The column scaled divides by the missing fraction except at the quarter budget, where it equals regret. gain is mean unscaled loss of the method listed in that row minus that of the rule named in paired_vs. Positive gain favors the named comparison. Intervals are unadjusted two-sided 95 percent Student intervals on paired differences across the independent draws of a given size. Figure error bars are instead marginal standard errors.

## Two-batch experiment

    python -B two_batch.py

This separate run uses seed 539151. It overwrites two_batch.csv and prints paired means, intervals and win counts. Each of 24 new Gaussian draws gives three spectra and six budgets. There are 432 matched records, each with two losses. Positive gain means lower loss for the two-batch rule. Budget comparisons within a draw are dependent. Together the two experiments supply 4,464 scalar losses. The residual decoder in this diagnostic takes a polar without regularization.

## Batch lower bound

    python -B verify_rounds.py

This checks integer schedules, sign cancellation, the covariance swap and the sixth moment bound in Appendix H. Tensor Gauss-Hermite quadrature uses four nodes per variable, sufficient through degree seven in each variable. The same routine checks the centered cubic majorant at 5,440 quadrature nodes and the two signed trace inequalities at 10,880 node-degree pairs. The centered absolute third moment is bounded pointwise. Quadrature exactness applies to polynomials only. For the 64 finite symmetric laws on the nodes, the script also checks retained mass, marginal and operator bounds, the centered first moment and the final obstruction. Those finite first moments are not identified with Gaussian first moments. Floating-point checks only cover these finite examples.

## Query layout

    python -B diagram.py

The diagram is deterministic. It regenerates two-batches.pdf in this folder from the integer schedule used for the quarter-budget example.

## Lean proofs

The lean/ subdirectory is independent of the Python numerical experiments. It includes pinned toolchain information, ninety-one proof modules, the replay script and the axiom report. See lean/README.md for the assumptions and exact replay command.
