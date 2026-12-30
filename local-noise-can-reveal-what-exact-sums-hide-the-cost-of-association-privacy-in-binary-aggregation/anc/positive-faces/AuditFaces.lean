import Lean
import StrictFaces
import Vanishing

#check FaceSharp.lower
#check FaceSharp.attain
#check FaceSharp.upper
#check FaceSharp.normalized_one
#check FaceSharp.explicit_bound
#check FaceSharp.strict_two
#print Paper.jointRisk
#print Paper.StaticOrderTarget
#print Paper.FeedbackOrderTarget
#print Sprint.Faces
#print Spectral.S
#print axioms FaceSharp.lower
#print axioms FaceSharp.attain
#print axioms FaceSharp.strict_two

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let modules := ["FacesOnly","Vanishing","StrictFaces"]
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
