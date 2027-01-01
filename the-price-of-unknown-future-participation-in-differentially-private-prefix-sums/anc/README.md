# The Price of Unknown Future Participation in Differentially Private Prefix Sums

Kehan Ma, Ya Liu, Jiefu Li, Yongchao Li, Xianbei Liu, Bo Qu  
Preprint of January 1, 2027

## Paper

Compile roster.tex with pdfLaTeX three times in the same directory as authors.tex. The bibliography is in the source. The PDF has 32 pages with the original build.

## Formal verification

The Lean development proves the equivalence in Theorem 2 for all four ratios in the covariance model. The proof proceeds through the uniform finite inequalities of Proposition 4. See page 15 for the declaration map and Appendix B for the corresponding mathematical proof.

In formal/, use the toolchain in lean-toolchain and the Mathlib commit in lakefile.toml. In a new Lake workspace run the following commands.

    lake update
    lake exe cache get
    lake build Threshold

The final declarations are Roster.Depth.sandwich and Roster.Depth.exact_threshold in Threshold.lean. In Benchmark.lean, one = True restricts rosters to one reporter per round, and path = true selects the pathwise objective. The two flags give the four comparisons.

For an additional PowerShell check after building the dependencies, run ./verify.ps1 from formal/. It compiles all 27 modules in dependency order with warnings treated as errors and checks the printed axiom lists of 102 declarations. The output from the preprint build is in formal/axioms.txt.

## Numerical checks

We used Python 3.13.15. The direct package versions used in this run appear in requirements.txt. From the top level of the supplement run

    python -m pip install -r requirements.txt
    python -B checks/tables.py
    python -B checks/comparison.py
    python -B checks/horizon.py
    python -B checks/normalization.py
    python -B checks/walsh.py

The first script prints the aligned-burst bounds of Appendix D and the replay costs of Section 7. It writes the floating-point bounds to checks/replay-results.json. Reference output is in results/. The replay uses de-identified support antichains together with the history partitions from the original rosters. The data permit recomputation of the reported programs without the original availability traces. See Appendix E for the reconstruction and the numerical error checks.

The remaining scripts check the Gram identity and common-prefix construction, horizon parameters, error normalizations and Walsh estimates on finite instances. Numerical solver output can vary slightly across platforms.
