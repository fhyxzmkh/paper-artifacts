import Lean
import FaceRate

#check FaceRate.lower
#check FaceRate.sandwich
#print FaceRate.valid
#print FaceRate.optimum
#print Paper.rateTarget
#print Paper.momentOrder
#print axioms FaceRate.sandwich

#check Balanced.lower
#check Balanced.upper
#check Balanced.first_two
#check Balanced.construct
#check Balanced.realize
#print Balanced.Overlap
#print Balanced.momentRatio
#print Sprint.fourth
#print Paper.jointRisk
#print Paper.StaticOrderTarget
#print Paper.FeedbackOrderTarget
#print Sprint.Faces
#print Spectral.S
#print axioms Balanced.lower
#print axioms Balanced.upper
#print axioms Balanced.first_two

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let modules := ["EnergyTools","BoundedModel","JointChoice","Bounded","FaceRate"]
  let mut total := 0
  let mut decls := 0
  for target in modules do
    let declarations := env.constants.fold (init := #[]) fun names name info =>
      match env.getModuleIdxFor? name with
      | some idx =>
        if env.header.moduleNames[idx]!.toString == target then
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
      throwError "No theorems audited for {target}"
    logInfo m!"{target} / {theorems} theorem declarations out of {declarations.size}."
    total := total + theorems
    decls := decls + declarations.size
  logInfo m!"Checked {total} theorem axiom lists and {decls} declarations."
