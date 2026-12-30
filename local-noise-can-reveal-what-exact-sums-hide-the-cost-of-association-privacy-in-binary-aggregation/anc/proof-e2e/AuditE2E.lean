import Simulation
import TwoBit
import GaussianLink
import CountableIID
import IntegerCube
import LatticeLaw
import IntegerBaseline
import LatticeBounds
import IntegerTable
import Endpoints
import SignedRates
import Triples
import BlockChannel
import SparseFaces
import SparseMoments
import SparseSupport
import LatticeRecurrence
import TableComparison
import SparseSpectrum
import D1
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

#check Preprint.simulation
#print axioms Preprint.simulation
#check Preprint.signEmbedding
#print axioms Preprint.signEmbedding
#check Preprint.privateSum
#print axioms Preprint.privateSum
#check Preprint.recoveryFloor
#print axioms Preprint.recoveryFloor
#check Preprint.Two.optimalGain
#print axioms Preprint.Two.optimalGain
#check Preprint.Two.optimalInversion
#print axioms Preprint.Two.optimalInversion
#check Preprint.Two.exactTV
#print axioms Preprint.Two.exactTV
#check Preprint.Two.headline
#print axioms Preprint.Two.headline
#check Preprint.Gaussian.odds
#print axioms Preprint.Gaussian.odds
#check Preprint.Gaussian.root
#print axioms Preprint.Gaussian.root
#check Preprint.Gaussian.optimum
#print axioms Preprint.Gaussian.optimum
#check Preprint.Gaussian.tails_both
#print axioms Preprint.Gaussian.tails_both
#check Preprint.Gaussian.rawSecond
#print axioms Preprint.Gaussian.rawSecond
#check Preprint.Lattice.mass
#print axioms Preprint.Lattice.mass
#check Preprint.Lattice.oneMoment
#print axioms Preprint.Lattice.oneMoment
#check Preprint.Lattice.moments
#print axioms Preprint.Lattice.moments
#check Preprint.Lattice.boxMass
#print axioms Preprint.Lattice.boxMass
#check Preprint.Lattice.boxSecond
#print axioms Preprint.Lattice.boxSecond
#check Preprint.Lattice.series
#print axioms Preprint.Lattice.series
#check Preprint.Lattice.mix
#print axioms Preprint.Lattice.mix
#check Preprint.Lattice.partition
#print axioms Preprint.Lattice.partition
#check Preprint.Lattice.normalized
#print axioms Preprint.Lattice.normalized
#check Preprint.Lattice.centered
#print axioms Preprint.Lattice.centered
#check Preprint.Lattice.second
#print axioms Preprint.Lattice.second
#check Preprint.Lattice.integerBaseline
#print axioms Preprint.Lattice.integerBaseline
#check Preprint.Lattice.upperTail
#print axioms Preprint.Lattice.upperTail
#check Preprint.Lattice.certified
#print axioms Preprint.Lattice.certified
#check Preprint.Lattice.row1
#print axioms Preprint.Lattice.row1
#check Preprint.Lattice.row2
#print axioms Preprint.Lattice.row2
#check Preprint.Lattice.row3
#print axioms Preprint.Lattice.row3
#check Preprint.Lattice.row4
#print axioms Preprint.Lattice.row4
#check Preprint.Lattice.row5
#print axioms Preprint.Lattice.row5
#check Preprint.Lattice.row6
#print axioms Preprint.Lattice.row6
#check Preprint.independentExample
#print axioms Preprint.independentExample
#check Preprint.finiteComparison
#print axioms Preprint.finiteComparison
#check Preprint.Signed.leakage_eq
#print axioms Preprint.Signed.leakage_eq
#check Preprint.Signed.coord_eq
#print axioms Preprint.Signed.coord_eq
#check Preprint.Signed.joint_eq
#print axioms Preprint.Signed.joint_eq
#check Preprint.Signed.minimax
#print axioms Preprint.Signed.minimax
#check Preprint.Triple.covariance
#print axioms Preprint.Triple.covariance
#check Preprint.Triple.kernel
#print axioms Preprint.Triple.kernel
#check Preprint.Triple.formula
#print axioms Preprint.Triple.formula
#check Preprint.Triple.gain
#print axioms Preprint.Triple.gain
#check Preprint.Triple.marginal
#print axioms Preprint.Triple.marginal
#check Preprint.Triple.postPrivate
#print axioms Preprint.Triple.postPrivate
#check Preprint.Triple.postGain
#print axioms Preprint.Triple.postGain
#check Preprint.Triple.productLaw
#print axioms Preprint.Triple.productLaw
#check Preprint.Triple.sparseFaces
#print axioms Preprint.Triple.sparseFaces
#check Preprint.Triple.fourthBound
#print axioms Preprint.Triple.fourthBound
#check Preprint.Triple.conditions
#print axioms Preprint.Triple.conditions
#check Preprint.Triple.sparseSupport
#print axioms Preprint.Triple.sparseSupport
#check Preprint.Triple.risk
#print axioms Preprint.Triple.risk
#check D1Review.displayed_range
#print axioms D1Review.displayed_range
#check Paper.table1Threshold129Budget1_below_exact_display_lower
#print axioms Paper.table1Threshold129Budget1_below_exact_display_lower
#check Preprint.Lattice.initial
#print axioms Preprint.Lattice.initial
#check Preprint.Lattice.derivativeA
#print axioms Preprint.Lattice.derivativeA
#check Preprint.Lattice.recurrence
#print axioms Preprint.Lattice.recurrence
#check Preprint.Lattice.contribution
#print axioms Preprint.Lattice.contribution
#check Preprint.Comparison.row1
#print axioms Preprint.Comparison.row1
#check Preprint.Comparison.row2
#print axioms Preprint.Comparison.row2
#check Preprint.Comparison.row3
#print axioms Preprint.Comparison.row3
#check Preprint.Comparison.row4
#print axioms Preprint.Comparison.row4
#check Preprint.Comparison.row5
#print axioms Preprint.Comparison.row5
#check Preprint.Comparison.row6
#print axioms Preprint.Comparison.row6
#check Preprint.Triple.entry
#print axioms Preprint.Triple.entry
#check Preprint.Triple.alternatives
#print axioms Preprint.Triple.alternatives
#check Preprint.Triple.largest
#print axioms Preprint.Triple.largest

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let modules := ["RatesCore","SharpCore","EdgeCore","WindowsCore","DesignCore","EndpointCore","Simulation", "TwoBit", "GaussianLink", "CountableIID", "IntegerCube", "LatticeLaw", "IntegerBaseline", "LatticeBounds", "IntegerTable", "Endpoints", "SignedRates", "Triples", "BlockChannel", "SparseFaces", "SparseMoments", "SparseSupport", "LatticeRecurrence", "TableComparison", "SparseSpectrum", "D1"]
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


