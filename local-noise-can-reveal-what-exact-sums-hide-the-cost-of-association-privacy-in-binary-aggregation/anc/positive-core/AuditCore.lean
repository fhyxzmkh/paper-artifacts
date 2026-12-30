import Lean
import EndpointCore
import EdgeCore
import Paper.HalfCubeFixedLeakage
import Paper.Baselines

#check CorePaper.uniform_rates
#check CorePaper.joint_lower
#check CorePaper.coordinate_lower
#check CorePaper.common_mask
#check CorePaper.paired
#check CorePaper.no_leading_cost
#check CorePaper.old_output
#check CorePaper.cubic
#check CorePaper.gap
#check CorePaper.strict_edge
#check CorePaper.cubic_required
#check CorePaper.large_inner_product
#check CorePaper.prescribed
#check CorePaper.first_window
#check CorePaper.universal
#check CorePaper.power_fits
#check CorePaper.exact_form
#check CorePaper.exact_pure
#check CorePaper.exact_approx
#check Paper.halfCube_constantLeakage
#check Paper.proposition4_baselines
#check Paper.D_eq_zero_iff_independentResponse
#check Paper.D_eq_zero_iff_independentResponse_of_approxLDP
#check Paper.gaussianMomentValue_adjacent_orders
#check Paper.gaussianMomentValue_positive_attained
#check Paper.saturation_risk_limit

#print Paper.PureLDP
#print Paper.Calibrated
#print Paper.D
#print Paper.Dfb
#print Paper.jointRisk
#print Paper.coordinateRisk
#print Paper.rateTarget
#print Paper.momentOrder
#print Paper.normalMinimax
#print Paper.GaussianMomentFeasible
#print Paper.StaticOrderTarget
#print Paper.FeedbackOrderTarget
#print Paper.ScaleRegime.valid
#print Paper.ScaleRegime.metric
#print Paper.ScaleRegime.value
#print Sprint.Faces
#print Spectral.S
#print Balanced.Overlap
#print Balanced.momentRatio
#print Sprint.fourth
#print FaceRate.valid
#print FaceRate.optimum
#print CorePaper.metric
#print CorePaper.limitRisk
#print CorePaper.base
#print CorePaper.output
#print CorePaper.leak
#print CorePaper.sameMask
#print CorePaper.isotropic
#print CorePaper.tailProb
#print CorePaper.window
#print CorePaper.family
#print CorePaper.best
#print CorePaper.Design
#print CorePaper.fits
#print CorePaper.feedbackBest

#print axioms CorePaper.uniform_rates
#print axioms CorePaper.joint_lower
#print axioms CorePaper.coordinate_lower
#print axioms CorePaper.common_mask
#print axioms CorePaper.paired
#print axioms CorePaper.no_leading_cost
#print axioms CorePaper.old_output
#print axioms CorePaper.cubic
#print axioms CorePaper.gap
#print axioms CorePaper.strict_edge
#print axioms CorePaper.cubic_required
#print axioms CorePaper.large_inner_product
#print axioms CorePaper.prescribed
#print axioms CorePaper.first_window
#print axioms CorePaper.universal
#print axioms CorePaper.power_fits
#print axioms CorePaper.exact_form
#print axioms CorePaper.exact_pure
#print axioms CorePaper.exact_approx
#print axioms Paper.halfCube_constantLeakage
#print axioms Paper.proposition4_baselines
#print axioms Paper.D_eq_zero_iff_independentResponse
#print axioms Paper.D_eq_zero_iff_independentResponse_of_approxLDP
#print axioms Paper.gaussianMomentValue_adjacent_orders
#print axioms Paper.gaussianMomentValue_positive_attained
#print axioms Paper.saturation_risk_limit

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let modules := ["RatesCore","SharpCore","EdgeCore","WindowsCore","DesignCore","EndpointCore"]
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


