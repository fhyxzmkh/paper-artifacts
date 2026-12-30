import Lean
import Lean.Replay
import Faces
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Paper.AverageMask
import Paper.ClippedProductComparisons
import Paper.Covariance
import Paper.DirectInversion
import Paper.FeedbackProduct
import Paper.FiniteCounterexample
import Paper.GaussianClaims
import Paper.IntegerThresholdRows1024
import Paper.IntegerThresholdRows256
import Paper.IntegerThresholdRows512
import Paper.Intro
import Paper.Model
import Paper.Table2ApproxSeparation
import Paper.Table2DirectRisk
import Paper.Table2PureLower
import RatesCore
import SharpCore
/- Check the project declarations in an environment containing only the
external dependencies. Lean's kernel checks the translated proof terms again.
This checker is a build tool and is never imported by the mathematical files. -/
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 12000

run_cmd do
  let env ← getEnv
  let modules := ((← IO.FS.readFile "extensions.txt").splitOn "\n").map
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
