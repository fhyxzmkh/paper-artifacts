import Lean
import Boundary

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let declarations := env.constants.fold (init := #[]) fun names name info =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let moduleName := env.header.moduleNames[idx]!
      if ["Algebra","Bases","Channel","Overlap","Density","Score","ProductLaw","Mean","Bias","Variance","Moments","Risk","Reduction","Contraction","Geometry","Bilinear","Pairs","Diagonal","Linear","Single","GaussianGain","NormalBound","Sequence","Separation","General","Faces","FourthControl","Boundary"].contains moduleName.toString then
        names.push (name, info)
      else
        names
    | none => names
  let mut theorems : Nat := 0
  for (name, info) in declarations.qsort (fun a b => Name.lt a.1 b.1) do
    if let .axiomInfo _ := info then
      throwError "Forbidden project axiom: {name}"
    let used ← collectAxioms name
    for axiomName in used do
      unless allowed.contains axiomName do
        throwError "{name} depends on forbidden axiom {axiomName}"
    if let .thmInfo _ := info then
      theorems := theorems + 1
      logInfo m!"{name}: {used.toList}"
  if theorems == 0 then
    throwError "No imported project theorems were audited"
  logInfo m!"Checked {theorems} theorem axiom lists and {declarations.size} declarations."


