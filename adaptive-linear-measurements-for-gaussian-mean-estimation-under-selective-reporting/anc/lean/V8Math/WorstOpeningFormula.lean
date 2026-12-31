import V8Math.WorstOpeningOptimizer
import V8Math.PlaneRotation
import V8Math.SignMoments

open Real Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace V8.RealModel.WorstOpening
noncomputable section

def openEvent (c : ℝ) : Set (ℝ × ℝ) := (closedEvent c)ᶜ

@[simp] theorem mem_openEvent {c : ℝ} {xy : ℝ × ℝ} :
    xy ∈ openEvent c ↔ c < |xy.1-xy.2| := by
  change ¬ |xy.1-xy.2| ≤ c ↔ c < |xy.1-xy.2|
  exact not_le

def openingProbability (c : ℝ) (p : Measure ℝ) : ℝ := (p.prod p).real (openEvent c)

private theorem openEvent_measurable (c : ℝ) : MeasurableSet (openEvent c) :=
  (closedEvent_closed c).measurableSet.compl

private theorem openEvent_section (c x : ℝ) :
    (fun y : ℝ ↦ (x,y)) ⁻¹' openEvent c = (Icc (x-c) (x+c))ᶜ := by
  ext y
  change ¬ |x-y| ≤ c ↔ ¬ (x-c ≤ y ∧ y ≤ x+c)
  apply not_congr
  rw [abs_le]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hl,hr⟩
    exact ⟨by linarith,by linarith⟩

theorem gaussian_openingProbability {c : ℝ} (hc : 0 ≤ c) :
    openingProbability c G = 2*Q (c/√2) := by
  let s := √(2:ℝ)
  have hs : 0<s := by positivity [s]
  have ha : (1/s)^2+(-1/s)^2=1 := by
    have he : s^2=2 := Real.sq_sqrt (by norm_num)
    rw [div_pow,div_pow,he]
    norm_num
  have hp := planeMix_preserving ha
  let C := (Icc (0 - c/s) (0 + c/s))ᶜ
  have hm : MeasurableSet C := measurableSet_Icc.compl
  have he : openEvent c = (planeMix (1/s) (-1/s)) ⁻¹' C := by
    ext xy
    change ¬ |xy.1-xy.2| ≤ c ↔ ¬ (0-c/s ≤ planeMix (1/s) (-1/s) xy ∧
      planeMix (1/s) (-1/s) xy ≤ 0+c/s)
    have he' : planeMix (1/s) (-1/s) xy = (xy.1-xy.2)/s := by
      unfold planeMix
      ring
    rw [he',zero_sub,zero_add,← abs_le,abs_div,abs_of_pos hs,div_le_div_iff_of_pos_right hs]
  rw [openingProbability,he,hp.measureReal_preimage hm.nullMeasurableSet]
  change G.real (Icc (0-c/s) (0+c/s))ᶜ = _
  rw [measureReal_compl measurableSet_Icc,probReal_univ]
  change 1 - window (c/s) G 0 = _
  rw [gaussian_window_formula (div_nonneg hc hs.le),sub_zero,add_zero]
  change 1-(1-Q (c/s)-Q (c/s)) = 2*Q (c/s)
  ring

private def centerSet : Set ℝ := Icc (-centralRadius) centralRadius

private def centerFlag : ℝ → ℝ := centerSet.indicator (fun _ ↦ 1)

private theorem centerFlag_measurable : Measurable centerFlag :=
  measurable_const.indicator measurableSet_Icc

private theorem centerFlag_bound (x : ℝ) : ‖centerFlag x‖ ≤ 1 := by
  by_cases hx : x∈centerSet <;> norm_num [centerFlag,Set.indicator,hx]

private theorem centerPair_open_zero {c : ℝ} (hc : 1.35 ≤ c) :
    (∫ xy in openEvent c, centerFlag xy.1*centerFlag xy.2 ∂(G.prod G)) = 0 := by
  rw [← integral_zero (ℝ × ℝ) ℝ (μ:=(G.prod G).restrict (openEvent c))]
  apply setIntegral_congr_fun (openEvent_measurable c)
  intro xy hxy
  by_cases hx₁ : xy.1∈centerSet
  · by_cases hx₂ : xy.2∈centerSet
    · exfalso
      apply hxy
      change |xy.1-xy.2| ≤ c
      rw [abs_le]
      have h₁ : xy.1∈Icc (-centralRadius) centralRadius := hx₁
      have h₂ : xy.2∈Icc (-centralRadius) centralRadius := hx₂
      have hz := centralRadius_bounds.2
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hc,hz]
    · simp [centerFlag,Set.indicator,hx₂]
  · simp [centerFlag,Set.indicator,hx₁]

private theorem centerPair_cross_symm (c : ℝ) :
    (∫ xy in openEvent c, centerFlag xy.2 ∂(G.prod G)) =
      ∫ xy in openEvent c, centerFlag xy.1 ∂(G.prod G) := by
  let F := (openEvent c).indicator (fun xy : ℝ × ℝ ↦ centerFlag xy.1)
  have he (xy : ℝ × ℝ) : F xy.swap =
      (openEvent c).indicator (fun xy : ℝ × ℝ ↦ centerFlag xy.2) xy := by
    have hs : xy.swap ∈ openEvent c ↔ xy ∈ openEvent c := by
      change ¬ |xy.2-xy.1|≤c ↔ ¬ |xy.1-xy.2|≤c
      rw [abs_sub_comm]
    by_cases hx : xy ∈ openEvent c
    · simp [F,Set.indicator,hx,hs.mpr hx]
    · have hswap : xy.swap ∉ openEvent c := fun h ↦ hx (hs.mp h)
      simp [F,Set.indicator,hx,hswap]
  rw [← integral_indicator (openEvent_measurable c), ← integral_indicator (openEvent_measurable c)]
  calc
    _ = ∫ xy : ℝ × ℝ, F xy.swap ∂(G.prod G) :=
      integral_congr_ae (ae_of_all _ fun x ↦ (he x).symm)
    _ = _ := integral_prod_swap F

private theorem centerPair_cross {c : ℝ} (hc : 0 ≤ c) :
    (∫ xy in openEvent c, centerFlag xy.1 ∂(G.prod G)) =
      ∫ x in centerSet, (Q (c-x)+Q (c+x)) ∂G := by
  let F := (openEvent c).indicator (fun xy : ℝ × ℝ ↦ centerFlag xy.1)
  have hi : Integrable F (G.prod G) := by
    apply Integrable.of_bound
      ((centerFlag_measurable.comp measurable_fst).indicator (openEvent_measurable c)).aestronglyMeasurable 1
    exact ae_of_all _ fun x ↦ by
      change ‖F x‖ ≤ 1
      dsimp only [F]
      by_cases h : x ∈ openEvent c
      · rw [indicator_of_mem h]
        exact centerFlag_bound x.1
      · rw [indicator_of_notMem h]
        norm_num
  rw [← integral_indicator (openEvent_measurable c),integral_prod _ hi,
    ← integral_indicator (show MeasurableSet centerSet from measurableSet_Icc)]
  congr 1
  funext x
  have he (y : ℝ) : F (x,y) =
      centerFlag x * ((Icc (x-c) (x+c))ᶜ).indicator (1 : ℝ → ℝ) y := by
    have hs : (x,y) ∈ openEvent c ↔ y ∈ (Icc (x-c) (x+c))ᶜ := by
      rw [← openEvent_section]
      rfl
    by_cases hy : y ∈ (Icc (x-c) (x+c))ᶜ
    · simp [F,Set.indicator,hy,hs.mpr hy]
    · have hxy : (x,y) ∉ openEvent c := fun h ↦ hy (hs.mp h)
      simp [F,Set.indicator,hy,hxy]
  simp_rw [he]
  rw [integral_const_mul,integral_indicator_one measurableSet_Icc.compl,
    measureReal_compl measurableSet_Icc,probReal_univ]
  change centerFlag x * (1-window c G x) = _
  rw [gaussian_window_formula hc]
  by_cases hx : x ∈ centerSet
  · simp [centerFlag, Set.indicator,hx]; ring
  · simp [centerFlag, Set.indicator,hx]

theorem opening_integral_conversion (c : ℝ) :
    (∫ x in centerSet, (Q (c-x)+Q (c+x)) ∂G) =
      ∫ x in centerSet, phi x*(Q (c-x)+Q (c+x)) := by
  have hs : MeasurableSet centerSet := measurableSet_Icc
  rw [←integral_indicator hs, integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0),
    ←integral_indicator hs]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by by_cases hx : x∈centerSet <;> simp [Set.indicator,hx,phi]

theorem extremal_openingProbability {c : ℝ} (hc : 1.35 ≤ c) :
    openingProbability c (ratioLaw extremalRatio) =
      4.5*Q (c/√2)-3*(∫ x in Icc (-centralRadius) centralRadius,
        phi x*(Q (c-x)+Q (c+x))) := by
  let p := ratioLaw extremalRatio
  let E := openEvent c
  have mE := openEvent_measurable c
  have hr := extremalRatio_norm
  have hn (x : ℝ) : 0 ≤ extremalRatio x := by linarith [(hr.bounds x).1]
  have hi := bounded_prod_integrable hr.measurable hr.measurable (ratio_norm hr) (ratio_norm hr)
  have hreopen : openingProbability c p =
      ∫ xy in E, extremalRatio xy.1 * extremalRatio xy.2 ∂(G.prod G) := by
    change ((ratioLaw extremalRatio).prod (ratioLaw extremalRatio)).real E = _
    rw [Measure.real_def,ratioLaw,prod_withDensity hr.measurable.ennreal_ofReal
      hr.measurable.ennreal_ofReal,withDensity_apply _ mE]
    simp_rw [← ENNReal.ofReal_mul (hn _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (ae_of_all _ fun xy ↦ mul_nonneg (hn xy.1) (hn xy.2))]
    exact ENNReal.toReal_ofReal (integral_nonneg fun xy ↦ mul_nonneg (hn xy.1) (hn xy.2))
  have hOne : IntegrableOn (fun _ : ℝ × ℝ ↦ (1:ℝ)) E (G.prod G) :=
    (integrable_const _).integrableOn
  have hLeft : IntegrableOn (fun xy : ℝ × ℝ ↦ centerFlag xy.1) E (G.prod G) := by
    apply Integrable.integrableOn
    apply Integrable.of_bound (centerFlag_measurable.comp measurable_fst).aestronglyMeasurable 1
    exact ae_of_all _ fun x ↦ centerFlag_bound x.1
  have hRight : IntegrableOn (fun xy : ℝ × ℝ ↦ centerFlag xy.2) E (G.prod G) := by
    apply Integrable.integrableOn
    apply Integrable.of_bound (centerFlag_measurable.comp measurable_snd).aestronglyMeasurable 1
    exact ae_of_all _ fun x ↦ centerFlag_bound x.2
  have hBoth : IntegrableOn (fun xy : ℝ × ℝ ↦ centerFlag xy.1*centerFlag xy.2) E (G.prod G) :=
    (bounded_prod_integrable centerFlag_measurable centerFlag_measurable
      centerFlag_bound centerFlag_bound).integrableOn
  rw [hreopen]
  calc
    _ = ∫ xy in E, (9/4)*(1:ℝ) - (3/2)*centerFlag xy.1 - (3/2)*centerFlag xy.2 +
          centerFlag xy.1*centerFlag xy.2 ∂(G.prod G) := by
      apply setIntegral_congr_fun mE
      intro xy _
      change (3/2-centerFlag xy.1)*(3/2-centerFlag xy.2) = _
      ring
    _ = _ := by
      have he₁ := integral_add (((hOne.const_mul (9/4)).sub (hLeft.const_mul (3/2))).sub
        (hRight.const_mul (3/2))) hBoth
      have he₂ := integral_sub ((hOne.const_mul (9/4)).sub (hLeft.const_mul (3/2))) (hRight.const_mul (3/2))
      have he₃ := integral_sub (hOne.const_mul (9/4)) (hLeft.const_mul (3/2))
      simp only [Pi.sub_apply] at he₁ he₂
      rw [he₁,he₂,he₃,integral_const_mul,integral_const_mul,integral_const_mul,
        setIntegral_const,smul_eq_mul,mul_one,
        centerPair_open_zero hc,centerPair_cross_symm,centerPair_cross (by linarith),
        opening_integral_conversion]
      change (9/4)*openingProbability c G -
        (3/2)*(∫ x in centerSet, phi x*(Q (c-x)+Q (c+x))) -
        (3/2)*(∫ x in centerSet, phi x*(Q (c-x)+Q (c+x))) + 0 = _
      rw [gaussian_openingProbability (by linarith : 0≤c)]
      unfold centerSet
      ring

theorem worst_opening_probability {c : ℝ} (hc : 1.35 ≤ c) {p : Measure ℝ}
    (hp : InBand 0 (1/2) p) :
    openingProbability c p ≤ 4.5*Q (c/√2)-3*(∫ x in Icc (-centralRadius) centralRadius,
      phi x*(Q (c-x)+Q (c+x))) := by
  let P : ProbabilityMeasure ℝ := ⟨p,hp.1⟩
  let _ := hp.1
  have hh := extremal_minimizes_closedCost hc (mem_laws.mpr hp : P∈laws)
  rw [← extremal_openingProbability hc]
  let _ := extremalRatio_norm.probability
  unfold openingProbability openEvent
  rw [measureReal_compl (closedEvent_closed c).measurableSet,
    measureReal_compl (closedEvent_closed c).measurableSet,probReal_univ,probReal_univ]
  change 1-closedCost c P ≤ 1-closedCost c extremalRatio_norm.toLaw
  exact sub_le_sub_left hh 1

theorem worst_opening_attained {c : ℝ} (hc : 1.35 ≤ c) :
    InBand 0 (1/2) (ratioLaw extremalRatio) ∧
    openingProbability c (ratioLaw extremalRatio) =
      4.5*Q (c/√2)-3*(∫ x in Icc (-centralRadius) centralRadius,
        phi x*(Q (c-x)+Q (c+x))) :=
  ⟨mem_laws.mp extremalRatio_norm.mem_laws,extremal_openingProbability hc⟩

theorem openingProbability_translate {p : Measure ℝ} [SFinite p] (c t : ℝ) :
    openingProbability c (p.map (fun x ↦ x+t)) = openingProbability c p := by
  have ht : Measurable (fun x : ℝ ↦ x+t) := measurable_id.add_const t
  have he : Prod.map (fun x : ℝ ↦ x+t) (fun x : ℝ ↦ x+t) ⁻¹' openEvent c = openEvent c := by
    ext xy
    change ¬ |xy.1+t-(xy.2+t)|≤c ↔ ¬ |xy.1-xy.2|≤c
    rw [show xy.1+t-(xy.2+t)=xy.1-xy.2 by ring]
  rw [openingProbability,Measure.real_def,Measure.map_prod_map p p ht ht,
    Measure.map_apply (ht.prodMap ht) (openEvent_measurable c),he]
  rfl

theorem worst_opening_probability_in_band {c μ ε : ℝ} (hc : 1.35 ≤ c) (he : ε ≤ 1/2)
    {p : Measure ℝ} (hp : InBand μ ε p) :
    openingProbability c p ≤ 4.5*Q (c/√2)-3*(∫ x in Icc (-centralRadius) centralRadius,
      phi x*(Q (c-x)+Q (c+x))) := by
  let _ := hp.1
  have hcenter := hp.translate (-μ)
  rw [add_neg_cancel] at hcenter
  obtain ⟨hprob,w,hw,hbounds,hmeasure⟩ := hcenter
  have hwide : InBand 0 (1/2) (p.map (fun x ↦ x + -μ)) := by
    refine ⟨hprob,w,hw,?_,hmeasure⟩
    filter_upwards [hbounds] with x hx
    exact ⟨by linarith only [he,hx.1],by linarith only [he,hx.2]⟩
  have h := worst_opening_probability hc hwide
  rwa [openingProbability_translate] at h

end
end V8.RealModel.WorstOpening
