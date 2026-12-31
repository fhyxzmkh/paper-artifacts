# Lean 4 proofs

[Statement index](STATEMENTS.md) · [Entry point](SelectiveReporting.lean) · [Recorded axiom reports](recorded-axioms.txt) · [Types and axioms of the entry points](checked-types.txt)

## Scope

The entry point checks the declarations for Theorems 1, 2, 3 and 6, Proposition 4, Lemma 5, Figure 1 and the 12-bit comparison for exact inputs. The statement names in Appendix J are relative to `V8.RealModel`. The index links to the module defining each result. Inspect the definitions and the hypotheses when comparing a Lean type with the text.

Appendix J describes the larger development used for the original verification. This distribution includes the dependency closure for the paper's statements. It contains 2,956 V8Math source modules, 24 Readout12 files including the entry module, and a separate entry point for this distribution. The number of files in the original build therefore differs from the number shipped here. The recorded axiom reports are extracts for the 23 declarations checked by this entry point, not a log of every auxiliary lemma.

The result for exact inputs with randomized 12-bit answers uses a different observation model from Appendix H. The threshold comparison in Appendix G, the noisy digital storage experiment in Appendix H and the numerical risks in Appendix I rely on the arguments in the preprint and the [numerical checks](../computations/README.md).

The [entry-point transcript](checked-types.txt) was produced using the previously built V8Math objects and a fresh build of the 24 Readout12 files. The 23 axiom lists matched the archived records.

## Build

Use Lean 4.37.0 through elan, Git and the Lake installation bundled with Lean. The manifest pins Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. From this directory run

```sh
lake exe cache get
lake build SelectiveReporting
lake env lean SelectiveReporting.lean
```

The first step obtains external dependencies. The second compiles the modules required by the preprint. A full first build is substantial. The last command prints types and axiom dependencies again even if the target was already built. The expected axiom names are `propext`, `Classical.choice` and `Quot.sound`. No precompiled project objects are distributed.
