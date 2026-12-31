import V8Math.FairForecast
import V8Math.CenterRank

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {B : J → Option I → ℝ} {A : K → Option I → ℝ} {r : Option I → ℝ}
  {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {u η : ℝ}

abbrev centerPair (I : Type) [Fintype I] (P Q : Measure ℝ) :=
  fairLaw (centerInput I P) (centerInput I Q)

abbrev centerRead (B : J → Option I → ℝ) := fairRead (projectRows B)
abbrev fairDir (r : Option I → ℝ) := fairFeature (centerAxis r)

def signPower (P Q : Measure ℝ) (B : J → Option I → ℝ) :=
  forecastPower (centerPair I P Q) (centerRead B) fairSign

def axisPower (P Q : Measure ℝ) (B : J → Option I → ℝ) (r : Option I → ℝ) :=
  forecastPower (centerPair I P Q) (centerRead B) (fairDir r)

omit [Fintype J] in
theorem centerRead_meas (B : J → Option I → ℝ) : Measurable (centerRead B) :=
  fairRead_meas (projectRows_meas _)

theorem centerAxis_meas (r : Option I → ℝ) : Measurable (centerAxis r) := by
  rw [funext (centerAxis_eq r)]
  exact ((rowRead_meas _).comp measurable_fst).add (measurable_snd.const_mul _)

theorem fairDir_lp (hp : CenterAlt P u η) (hq : CenterAlt Q u η) (r : Option I → ℝ) :
    MemLp (fairDir r) 2 (centerPair I P Q) :=
  fairFeature_lp (centerAxis_meas r) (hp.axis_lp r) (hq.axis_lp r)

theorem signPower_bound (ho : OrthoRows B) (hp : CenterAlt P u η) (hq : CenterAlt Q u η)
    (he : 0 ≤ η) : signPower P Q B ≤ 2*(sampleTrace B*η) :=
  sign_forecast_entropy (mul_nonneg (sampleTrace_nonneg B) he) (projectRows_meas _)
    (center_projection_kl ho hp.entropy hp.mean) (center_projection_kl ho hq.entropy hq.mean)

theorem axisPower_bound (ho : OrthoRows B) (hv : leverage B none < 1)
    (hp : CenterAlt P u η) (hq : CenterAlt Q u η) (he : 0 ≤ η) :
    axisPower P Q B (residualRow B none) ≤ 2*(Fintype.card J*η) :=
  aux_forecast_entropy (by positivity) (projectRows_meas B) (centerAux_meas B)
    (center_joint_kl ho hv hp.entropy hp.mean) (center_joint_kl ho hv hq.entropy hq.mean)
      (hp.axis_lp _) (hq.axis_lp _)

theorem extra_rows_kl (ho : OrthoRows (Sum.elim B A)) (hp : CenterAlt P u η) :
    klDiv ((centerInput I P).map (fun x => (projectRows B x,projectRows A x)))
      ((gaussianRows J).prod (gaussianRows K)) ≤
    ENNReal.ofReal (sampleTrace (Sum.elim B A)*η) := by
  let U : (J ⊕ K → ℝ) → (J → ℝ) × (K → ℝ) :=
    fun z => (fun i => z (.inl i),fun i => z (.inr i))
  have hu : MeasurePreserving U (gaussianRows (J ⊕ K)) ((gaussianRows J).prod (gaussianRows K)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ K => standardG)
  have ht := klDiv_map_le ((centerInput I P).map (projectRows (Sum.elim B A)))
    (gaussianRows (J ⊕ K)) hu.measurable
  rw [Measure.map_map hu.measurable (projectRows_meas _),hu.map_eq] at ht
  exact ht.trans (center_projection_kl ho hp.entropy hp.mean)

theorem center_joint_entropy (ho : OrthoRows (Sum.elim B A))
    (hp : CenterAlt P u η) (hq : CenterAlt Q u η) (he : 0 ≤ η) :
    signPower P Q B+(∑ i, axisPower P Q B (A i)) ≤ 2*(sampleTrace (Sum.elim B A)*η) := by
  have ha (i : K) : fairDir (A i) = fairAxis (projectRows A) i := rfl
  have hu (i : K) : MemLp (fairAxis (projectRows A) i) 2 (centerPair I P Q) := by
    rw [← ha]
    exact fairDir_lp hp hq (A i)
  unfold signPower axisPower
  simp_rw [ha]
  exact joint_entropy (mul_nonneg (sampleTrace_nonneg _) he) (projectRows_meas B) (projectRows_meas A)
    (extra_rows_kl ho hp) (extra_rows_kl ho hq) hu

end
end V8.RealModel
