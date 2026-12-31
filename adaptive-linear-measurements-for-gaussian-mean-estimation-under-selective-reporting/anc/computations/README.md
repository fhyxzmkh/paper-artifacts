# Numerical checks

Use Python 3.10 or later and NumPy. Run the following commands from this directory with assertions enabled. The code uses no external data.

```sh
python -m pip install numpy
python -B verify.py
python -B verify.py --full --workers 4
```

The quick run checks the 45 parameter tuples in [Table 2](table2.csv) and the plotted staircase in [Figure 1](figure1.txt). It also recomputes the 600,000 versus 860,000 comparison, the threshold and readout inequalities, and the eight risks in [Table 3](table3.csv). See [sample output](quick-check.txt). See the [interval certificate output](interval-check.txt) for the two panels. The full run additionally recomputes the interval bounds for all 45 rows and checks the coverage of the risk and budget ranges in Theorem 6. Reduce the worker count when memory is limited.

| Source | Calculation |
| --- | --- |
| [P1_budget_band.py](P1_budget_band.py) | Panels A and B of Table 2 and the 31 steps of Figure 1 |
| [P0_budget_check.py](P0_budget_check.py) | The 600,000-query example in Section 8 |
| [check_v8_wide.py](check_v8_wide.py) and [check_v8_million.py](check_v8_million.py) | Shared enclosures for quantiles, moments and fixed designs |
| [check_count579.py](check_count579.py) | Appendix G, using the rank bound from Appendix F |
| [check_readout_12bit.py](check_readout_12bit.py) | Exact inputs and 12-bit answers |
| [check_input24.py](check_input24.py) | Appendix H, randomized 24-bit storage and noisy readout |
| [check_law_risks.py](check_law_risks.py) | Appendix I, deterministic quadrature under specified reporting laws |

Table 2 has 32 rows in panel A and 13 in panel B. The columns U, L and E are in millionths of mean squared error. E is zero in the CSV wherever the paper prints a dash. Table 3 reports both risks in millionths and their dimensionless ratio. To inspect the unrounded values, run `python -B check_law_risks.py` in a scratch copy of this directory. It writes `law_risks.csv`.

The finite certificates use integer or rational bounds after candidate grid points have been proposed. Table 3 uses numerical integration without interval certification. These checks rely on the analytic reductions in the paper.
