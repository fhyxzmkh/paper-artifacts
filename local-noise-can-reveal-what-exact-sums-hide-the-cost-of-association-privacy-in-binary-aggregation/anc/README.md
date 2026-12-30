# Reproducing the mathematical and numerical results

The statistics scripts and Lean proofs can be run independently. All inputs are defined mathematical objects or supplied numerical data. No private data are required.

## Quick checks

Use an unmodified extracted copy and Python 3.9 or newer to run python verify.py in the archive root before any build. This compares file bytes with SHA256SUMS. For the numerical routines, use Python 3.12 with NumPy and SciPy as described in computations/README.md.

From computations, run

~~~sh
python check.py
python two_bit.py
python baselines/additive.py
python baselines/table1_check.py
python baselines/audit.py
python triples.py
~~~

The script two_bit.py enumerates the four-category example in the introduction with exact fractions. Its output is recorded in two_bit.txt. The proof-e2e directory contains a Lean proof of the same example.

The first script checks supplied values for Tables 2–5. In baselines/compare.csv, the field approx records the inversion error of a feasible product. The approximate lower bound in Table 2 comes from baselines/approx_zero.py. These represent different quantities. The additive script checks the polynomial recurrence at a test point and prints the six upper endpoints for Appendix D.5. The table1_check script recomputes the displayed entries of Table 1 and checks the three-decimal range in Appendix D.1 by numerical Fourier inversion. The audit script checks the two propositions on existing mechanisms at selected parameters. The last enumerates the three-bit channel in Appendix F.9 using rational arithmetic. See computations/README.md for full numerical regeneration.

## Lean build

Extract under a short path, with elan, Lean 4.37.0, git and PowerShell 7 available. The Lake manifest pins mathlib. In the extracted root run ./rebuild.ps1 with network access for the initial dependency download. The script first builds the Paper library. It then builds regularity-lean, positive-review, positive-scalar, positive-spectrum, positive-channel, positive-faces, positive-bounded and positive-core, in that order. No precompiled objects are supplied. The full build requires substantial RAM and time. Reference logs from the final checks are kept in evidence. The final two checks can be repeated after the build by running ./build.ps1 -Names 'AuditCore,ReplayCore' inside positive-core.

The proof-e2e directory contains 19 further modules. After the build above, run ./build.ps1 inside it. Its README describes the recorded checks.

## Statement index

Paper uses positive counts for the release, an invertible transformation of the sign sums in the manuscript. The loss targets empirical proportions. The public feedback definitions compare transcript laws under equality of raw totals along common prefixes. The static risk is evaluated on fixed data.

| Manuscript | Source entry |
|---|---|
| Theorem 1 | CorePaper.uniform_rates, FaceRate.sandwich |
| Theorem 2, lower bounds | CorePaper.joint_lower and CorePaper.coordinate_lower |
| Theorem 2, masks | CorePaper.universal, CorePaper.paired |
| Propositions 3 and 4 | Paper.halfCube_constantLeakage and Paper.proposition4_baselines |
| Proposition 6 | Paper.gaussianMomentValue_adjacent_orders |
| Proposition 8 and Corollary 11 | CorePaper.exact_pure and CorePaper.exact_approx |
| Theorem 9 (Appendix A.5) | CorePaper.cubic_required and CorePaper.large_inner_product |
| Theorem 10 (Appendix A.5) | Sprint.finite_risk, CorePaper.cubic, CorePaper.gap and CorePaper.strict_edge |
| Appendix F.8 | CorePaper.prescribed, CorePaper.first_window, CorePaper.universal and CorePaper.power_fits |
| Sign sums, simulation, two-user example, Table 2, Appendices D.5 and F.9 | proof-e2e/claims.tsv |

See evidence/claims.tsv for source and transcript line numbers. Paths are relative to positive-core and line numbers for signatures and axioms refer to evidence/AuditCore.log.txt. The headings in this file are a navigation aid. Definitions in the source determine the formal meaning. The labels Cor10 and proposition8 in older library files reflect earlier numbering.

The positive-core folder combines prior results. The filter argument for the uniform rate is in positive-bounded/FaceRate.lean. The high-information reduction is in positive-channel/HighInformation.lean, with the first two orders in positive-faces/FacesOnly.lean. The finite positive-ratio reduction is in positive-bounded/Bounded.lean. The quadratic example in regularity-lean uses dimension 4^(i+1), beginning at 4. The separation requires no leakage bound.

## What was checked

The six mathematical modules in positive-core and the two audit modules were compiled again from the packaged sources using existing builds of earlier dependencies. The new axiom and kernel replay transcripts agreed with the archived transcripts. The integer comparison is checked in Python and in proof-e2e. AuditCore checks the axiom dependencies of the six mathematical modules and prints selected prior signatures. ReplayCore uses Lean's own kernel and the project import list in core-modules.txt. It rechecks mathematical declarations in an environment containing the external dependencies. Two distinct proofs of each of two same-name theorems are checked separately. The log lists ten compiler-only implementation declarations excluded from replay.

For Appendix C.3 the second-order 16-bit gain uses the exact root in Paper.pairGain16_root. For Appendix D.1, `D1Review.displayed_range` in `regularity-lean/D1.lean` proves that the six block-test accuracies, rounded to three decimal places, range from 0.503 to 0.530. See `evidence/D1.log.txt`.


Lean build transcripts in evidence have the extension .log.txt to distinguish them from TeX build logs.
