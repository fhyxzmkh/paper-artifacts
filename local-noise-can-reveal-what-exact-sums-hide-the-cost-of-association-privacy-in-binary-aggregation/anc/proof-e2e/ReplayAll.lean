import Mathlib.Analysis.Calculus.SmoothSeries
import Lean
import Lean.Replay
import Init
import Lean.Elab.Command
import Lean.Elab.Tactic.Decide
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Logic.Equiv.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Partition.Finpartition
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup
/- Check the project declarations in an environment containing only the
external dependencies. Lean's kernel checks the translated proof terms again.
This checker is a build tool and is never imported by the mathematical files. -/
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 12000

run_cmd do
  let env ← getEnv
  let modules := ((← IO.FS.readFile "all-modules.txt").splitOn "\n").map
    (fun k => k.trimAscii.toString.toName) |>.filter (!·.isAnonymous)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut nt : Nat := 0
  let mut dup : Nat := 0
  let mut skipped : Array Name := #[]
  for target in modules do
    if env.header.moduleNames.contains target then throwError "project module preloaded: {target}"
    let file ← findOLean target
    let parts ← readModuleDataParts #[file]
    let some (md,_) := parts[0]? | throwError "missing module {target}"
    for imp in md.imports do
      unless modules.contains imp.module || env.header.moduleNames.contains imp.module do
        throwError "missing import {imp.module} from {target}"
    for name in md.constNames, ci in md.constants do
      if let .axiomInfo _ := ci then throwError "project axiom {name}"
      if ci.isUnsafe || ci.isPartial then
        unless name.toString.endsWith "._unsafe_rec" || name.toString.endsWith ".ctorIdx._impl" do
          throwError "unexpected compiler-only declaration {name}"
        skipped := skipped.push name
        continue
      if env.contains name then
        if env.find? name != some ci then throwError "shadowing {name} in {target}"
        dup := dup+1
        continue
      if let some prev := decls[name]? then
        if ci != prev then
          match ci, prev with
          | .thmInfo t, .thmInfo t' =>
            unless t.type == t'.type && t.levelParams == t'.levelParams do
              throwError "different theorem types for {name} in {target}"
            let alt := Name.appendCore `Rechecked (Name.appendCore target name)
            if decls.contains alt || env.contains alt then throwError "name clash {alt}"
            decls := decls.insert alt (.thmInfo { t with name := alt, all := [alt] })
            nt := nt+1
            logInfo m!"Checking a second proof of {name} from {target} as {alt}."
            continue
          | _, _ => throwError "incompatible duplicate {name} in {target}"
        dup := dup+1
        continue
      if let .thmInfo _ := ci then nt := nt+1
      decls := decls.insert name ci
  logInfo m!"Skipped {skipped.size} compiler implementation declarations: {skipped}"
  let mut externalNames : NameSet := {}
  for (_,ci) in decls do
    for dep in ci.getUsedConstantsAsSet do
      if !decls.contains dep then externalNames := externalNames.insert dep
  let mut axs : NameSet := {}
  for dep in externalNames do
    unless env.contains dep do throwError "unresolved external declaration {dep}"
    for ax in (← collectAxioms dep) do
      unless [`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "forbidden axiom {ax} via {dep}"
      axs := axs.insert ax
  logInfo m!"External references checked: {externalNames.toList.length}. Axioms: {axs.toList}."
  let checked ← env.toKernelEnv.replay decls
  for (name,_) in decls do
    unless (checked.find? name).isSome do throwError "absent after replay: {name}"
  logInfo m!"Kernel replay passed for {modules.length} project modules. Checked {decls.size} distinct declarations, including {nt} theorems. Identical duplicates: {dup}."

