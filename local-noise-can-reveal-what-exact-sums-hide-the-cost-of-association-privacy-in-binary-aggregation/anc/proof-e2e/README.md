# Additional Lean proofs

This directory extends the proof library in the parent directory with 19 modules. They cover the sign-sum form of Theorem 1, the simulation bounds of Section 3.2, the two-user example, the six rows of Table 2, the integer mechanism of Appendix D.5, the Gaussian threshold connection in Appendix C.2 and the sparse channel of Appendix F.9.

## Finding a theorem

claims.tsv lists 93 entry points. The first 26 come from the core index and the others from this extension and Appendix D.1. Source paths start at the ancillary root. The signature and axiom columns refer to lines of evidence/AuditE2E.log.txt. Good starting points are SignedRates.lean, Simulation.lean, TwoBit.lean, TableComparison.lean, IntegerBaseline.lean and SparseMoments.lean.

D1.lean is identical to the copy in regularity-lean. It is included so that the audit can be built locally.

## Building

Use Lean 4.37.0 through elan and PowerShell 7. Build the parent library first with ../rebuild.ps1, then run ./build.ps1 in this directory. The default build compiles the modules with warnings as errors, checks the dependency boundary and prints the statement and axiom audit. To repeat the kernel checks run ./build.ps1 -Names 'ReplayNew,ReplayAnalytic'. A build with existing Mathlib artifacts can use the -PackagesDir option.

## Recorded checks

| Log in evidence | Content |
|---|---|
| AuditE2E.log.txt | Types and axioms of the 93 entry points, and an axiom check for 422 theorems |
| ReplayNew.log.txt | Kernel replay of the 19 modules, 404 declarations including 324 theorems |
| ReplayAnalytic.log.txt | Kernel replay of 381 project modules from an environment with external libraries only, 6,567 declarations including 5,296 theorems |
| FullBoundary.log.txt | Dependency and axiom check for all 835 mathematical modules, 15,343 declarations including 13,142 theorems |
| numeric.log.txt | Output of the Python checks in computations |

The two kernel replays cover overlapping sets of modules. FullBoundary checks dependencies and axioms across all 835 modules. ReplayAll.lean is available for an optional full kernel replay.

## Scope

Each row of Table 2 gives two lower bounds and four upper bounds. The integer column gives an upper bound on the mean squared error of the estimator in Appendix D.5.
