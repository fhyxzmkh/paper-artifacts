import V8Math.GramPower

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open ContinuousLinearMap
variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure α} {T : α → Ω}

theorem adjoint_setIntegral (ht : MeasurePreserving T Q P) (f : Lp ℝ 2 Q)
    {s : Set Ω} (hs : MeasurableSet s) :
    (∫ z in s, (adjoint (pullL2 ht) f) z ∂P) = ∫ y in T ⁻¹' s, f y ∂Q := by
  let d := s.indicator (fun _ => (1:ℝ))
  have hd : MemLp d 2 P := (memLp_const (1:ℝ)).indicator hs.nullMeasurableSet
  have h := adjoint_inner_left (pullL2 ht) (hd.toLp d) f
  rw [L2.inner_def,L2.inner_def] at h
  rw [← integral_indicator hs,← integral_indicator (ht.measurable hs)]
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · filter_upwards [hd.coeFn_toLp] with z hz
    simp only [RCLike.inner_apply,conj_trivial,hz]
    by_cases hzs : z ∈ s <;> simp [d,Set.indicator,hzs]
  · filter_upwards [pullL2_rep ht hd] with y hy
    simp only [RCLike.inner_apply,conj_trivial,hy]
    by_cases hys : T y ∈ s <;> simp [d,Set.indicator,hys]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem coordinateProjection_integral {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    (i : ι) {f : ℝ → ℝ} (hf : MemLp f 2 standardG) {s : Set (κ → ℝ)} (hs : MeasurableSet s) :
    (∫ z in s, coordinateProjection ho (some i) (hf.toLp f) z ∂gaussianRows κ) =
      ∫ r in projectRows B ⁻¹' s, f (r.1 i) ∂signInput ι 0 := by
  let g := pullL2 (gaussianCoord (some i)) (hf.toLp f)
  have he := appendReal_preserving ι
  rw [coordinateProjection,ContinuousLinearMap.comp_apply,adjoint_setIntegral _ _ hs]
  have eq : (∫ y in observeRows B ⁻¹' s, g y ∂gaussianRows (Option ι)) =
      ∫ r in projectRows B ⁻¹' s, g (appendReal r.1 r.2) ∂signInput ι 0 := by
    have h := setIntegral_map (μ := signInput ι 0) ((observeRows_meas B) hs)
      (Lp.stronglyMeasurable g).aestronglyMeasurable he.aemeasurable
    rw [he.map_eq] at h
    exact h
  refine eq.trans (integral_congr_ae ?_)
  exact ae_restrict_of_ae (he.quasiMeasurePreserving.ae (pullL2_rep (gaussianCoord (some i)) hf))

def reportProjection {B : κ → Option ι → ℝ} (ho : OrthoRows B) (f : LineL2) : RowsL2 κ :=
  ∑ i, coordinateProjection ho (some i) f

theorem reportProjection_integral {B : κ → Option ι → ℝ} (ho : OrthoRows B)
    {f : ℝ → ℝ} (hf : MemLp f 2 standardG) {s : Set (κ → ℝ)} (hs : MeasurableSet s) :
    (∫ z in s, reportProjection ho (hf.toLp f) z ∂gaussianRows κ) =
      ∫ r in projectRows B ⁻¹' s, ∑ i, f (r.1 i) ∂signInput ι 0 := by
  let p := fun i => coordinateProjection ho (some i) (hf.toLp f)
  have hi (i) := ((Lp.memLp (p i)).integrable (by norm_num)).restrict (s := s)
  have hi' (i : ι) : Integrable (fun r => f (r.1 i)) (signInput ι 0) := by
    rw [signInput_zero]
    exact ((hf.comp_measurePreserving (gaussianCoord i)).integrable (by norm_num)).comp_fst standardG
  have he : (fun z => reportProjection ho (hf.toLp f) z) =ᵐ[(gaussianRows κ).restrict s]
      fun z => ∑ i, p i z := by
    apply ae_restrict_of_ae
    filter_upwards [Lp.coeFn_finsetSum Finset.univ p] with z hz
    rw [Finset.sum_apply] at hz
    exact hz
  rw [integral_congr_ae he,integral_finsetSum _ (fun i _ => hi i),
    integral_finsetSum _ (fun i _ => (hi' i).restrict)]
  exact Finset.sum_congr rfl (fun i _ => coordinateProjection_integral ho i hf hs)

end
end V8.RealModel
