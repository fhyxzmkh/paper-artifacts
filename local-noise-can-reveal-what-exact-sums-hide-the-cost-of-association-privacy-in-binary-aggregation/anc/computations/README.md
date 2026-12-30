# Reproducing the statistical checks

This package contains the computations for the tables and the two-attribute joint-decoding example. The folder baselines covers the comparison with existing mechanisms (Tables 1 and 2 of the paper). It needs Python 3.12 or later and NumPy only. All inputs are public parameters or probability laws defined in the paper. No client dataset, network connection, generative model or GPU is used during execution.

Use Python 3.12 with NumPy and SciPy. The recorded run used Python 3.12.16, NumPy 2.5.5 and SciPy 1.18.1. Set OPENBLAS_NUM_THREADS and OMP_NUM_THREADS to 1 for comparison. Run from this directory with Python assertions enabled.

~~~sh
python baselines/leak.py
python baselines/order2.py
python baselines/compare.py
python baselines/audit.py
python baselines/approx_zero.py
python baselines/additive.py
python exact.py
python replication/FL-joint/certify.py
python replication/FL-frontier/risk.py
python replication/FL-frontier/witness.py
python check.py
python two_bit.py
~~~

- leak.py computes the equal-total block test for the hypercube mechanism and the best threshold. order2.py does the same for pairwise independent masks. compare.py searches in floating point, certifies the masks and the clipped product in rational arithmetic, and writes compare.csv. audit.py checks Propositions 3 and 4 and two of the masks by separate formulas, including brute force for three attributes.
- additive.py bounds the integer-output estimator in Appendix D.5. It uses an exact polynomial recurrence and rational intervals. The integrated check.py verifies all six printed upper endpoints against these intervals. This comparison is outside the binary model and the Lean development.
- approx_zero.py supplies both exact-hiding lower bounds for Table 2. It certifies an infeasible upper gain under approximate privacy, then uses a conservative prior-information bound. The approx column in compare.csv is the separate direct-inversion comparison in Appendix D.4. It must not be used as a lower bound. The mask upper endpoints used in approx_zero.py come from the displayed table and are checked against compare.csv by check.py.
- The table of closed-form witnesses (Appendix C) uses only the standard library. The numerator scale includes the interpolation denominator. Each sign-count layer is checked against a rational box. The script verifies the moments and uses an integer comparison of squared TV bounds to get the reported bits. In exact.csv the column ratio_upper refers to the unbiased estimator comparison only. The lower bound for arbitrary exact-equality decoders is minimax_zero_lower.
- The table of Gaussian constants uses gaussian.csv as candidate centers. The solver is unnecessary for verification. certify.py rebuilds certified.csv using outward interval bounds and a floating point preconditioner that is checked by the interval test.
- The table of finite minimax risks uses the gains in channels.csv and orders.csv. risk.py computes 60 risk intervals and writes minimax.csv. The endpoints use floating point arithmetic and may vary slightly across libraries. The displayed entries are rounded upper endpoints.
- witness.py checks every input matrix and all output pairs using exact fractions. The first output line gives the largest likelihood ratio and TV discrepancy. The second compares a joint estimator to the scalar lower bound.
- check.py compares the CSVs with the tabular data in tables.txt, extracted from the manuscript. It also recomputes rational bounds for the two binary lower bounds, integer noise, and the best integer threshold. It does not rerun the clipping or mask searches.

To regenerate the input gains and proposal centers, run the following two commands before the table calculations above. They overwrite numerical inputs in the package. Extreme binomial tails may underflow in double precision at very large windows. The numerical weights are research diagnostics and should not be deployed as exact private samplers.

~~~sh
python replication/FL-joint/channels.py
python replication/FL-joint/orders.py
~~~

The analytic results are proved in the paper. Numerical tests check the displayed examples and constants only.
