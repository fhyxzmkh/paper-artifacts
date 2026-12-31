import V8Math.PathDerivative
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Real MeasureTheory Set Filter
open scoped Real Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

theorem PathField.integral_lipschitz {X : Type} [MeasurableSpace X] {μ : Measure X}
    {a : ℝ} {F : ℝ → X → ℝ} {d : X → ℝ} (h : PathField a F d μ) :
    ∃ C : NNReal, LipschitzOnWith C (fun t => ∫ x, F t x ∂μ) (pathNear a) := by
  obtain ⟨M, hi, hM⟩ := h.env
  let C : NNReal := ⟨∫ x, M x ∂μ, integral_nonneg fun x => (hM x).nonneg⟩
  have hfi (t : ℝ) (ht : t ∈ pathNear a) : Integrable (F t) μ := by
    refine hi.mono' (h.meas t).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (hM x).1 t ht
  refine ⟨C, LipschitzOnWith.of_dist_le_mul (fun t ht u hu => ?_)⟩
  rw [Real.dist_eq, Real.dist_eq, ← integral_sub (hfi t ht) (hfi u hu)]
  have hk : |∫ x, F t x-F u x ∂μ| ≤ ∫ x, |F t x-F u x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => F t x-F u x)
  refine hk.trans ?_
  change _ ≤ (∫ x, M x ∂μ)*|t-u|
  rw [← integral_mul_const]
  exact integral_mono ((hfi t ht).sub (hfi u hu)).abs (hi.mul_const _) fun x => (hM x).2 t ht u hu

theorem ScorePath.Regular.test_lipschitz_near {I J : Type} [Fintype I]
    {q : ScorePath} (hq : q.Regular) {a : ℝ} (ha : a ∈ pathInterval)
    (B : J → I → ℝ) {F : ℝ → (J → ℝ) → ℝ} {D : (J → ℝ) → ℝ}
    (hF : BoundedPath a F D) :
    ∃ C : NNReal, LipschitzOnWith C (q.test B F) (pathNear a ∩ pathInterval) := by
  have hfield := (hF.observe B).mul (path_product (fun _ : I => hq.motion a ha))
  obtain ⟨C, hC⟩ := hfield.integral_lipschitz
  have he (b : ℝ) (hb : b ∈ pathInterval) :
      q.test B F b = ∫ x, F b (observeRows B x)*iidPDF I (q.pdf b) x := by
    let _ := hq.prob b hb
    exact iid_expect (hq.density b hb) ((hF.meas b).comp (observeRows_meas B))
  refine ⟨C, LipschitzOnWith.of_dist_le_mul (fun t ht u hu => ?_)⟩
  rw [he t ht.2, he u hu.2]
  exact hC.dist_le_mul _ ht.1 _ hu.1

/-- Integrate a derivative of a regular bounded test over the entire density path. -/
theorem ScorePath.Regular.test_integral_deriv_with_integrability {I J : Type} [Fintype I]
    {q : ScorePath} (hq : q.Regular) (B : J → I → ℝ)
    {F G : ℝ → (J → ℝ) → ℝ} {D : ℝ → ℝ}
    (hF : ∀ a ∈ pathInterval, BoundedPath a F (G a))
    (hD : ∀ a ∈ pathInterval, HasDerivWithinAt (q.test B F) (D a) pathInterval a) :
    IntervalIntegrable D volume (-1) 1 ∧
      (∫ a in (-1:ℝ)..1, D a) = q.test B F 1-q.test B F (-1) := by
  have hcont : ContinuousOn (q.test B F) pathInterval :=
    fun a ha => (hD a ha).continuousWithinAt
  have ha (a : ℝ) (ha : a ∈ Ioo (-1:ℝ) 1) : HasDerivAt (q.test B F) (D a) a :=
    (hD a (Ioo_subset_Icc_self ha)).hasDerivAt (Icc_mem_nhds ha.1 ha.2)
  have hb {a t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (hta : t ∈ pathNear a)
      {C : NNReal} (hL : LipschitzOnWith C (q.test B F) (pathNear a ∩ pathInterval)) :
      |D t| ≤ C := by
    have hNear : pathNear a ∈ 𝓝 t := isOpen_Ioo.mem_nhds hta
    have hIn : pathInterval ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    simpa only [(ha t ht).deriv, Real.norm_eq_abs] using norm_deriv_le_of_lipschitzOn
      (inter_mem hNear hIn) hL
  obtain ⟨C₁,h₁⟩ := hq.test_lipschitz_near (a := -3/4) (by norm_num [pathInterval]) B
    (hF _ (by norm_num [pathInterval]))
  obtain ⟨C₂,h₂⟩ := hq.test_lipschitz_near (a := -1/4) (by norm_num [pathInterval]) B
    (hF _ (by norm_num [pathInterval]))
  obtain ⟨C₃,h₃⟩ := hq.test_lipschitz_near (a := 1/4) (by norm_num [pathInterval]) B
    (hF _ (by norm_num [pathInterval]))
  obtain ⟨C₄,h₄⟩ := hq.test_lipschitz_near (a := 3/4) (by norm_num [pathInterval]) B
    (hF _ (by norm_num [pathInterval]))
  let K : ℝ := C₁+C₂+C₃+C₄
  have hK (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : |D t| ≤ K := by
    have hpp : -1 < t ∧ t < 1 := ht
    have hc₁ := C₁.coe_nonneg
    have hc₂ := C₂.coe_nonneg
    have hc₃ := C₃.coe_nonneg
    have hc₄ := C₄.coe_nonneg
    unfold K
    rcases le_or_gt t (-1/2) with h | h
    · have hu : t ∈ pathNear (-3/4) := ⟨by linarith only [hpp.1], by linarith only [h]⟩
      linarith only [hb ht hu h₁, hc₂, hc₃, hc₄]
    rcases le_or_gt t 0 with h' | h'
    · have hu : t ∈ pathNear (-1/4) := ⟨by linarith only [h], by linarith only [h']⟩
      linarith only [hb ht hu h₂, hc₁, hc₃, hc₄]
    rcases le_or_gt t (1/2) with h'' | h''
    · have hu : t ∈ pathNear (1/4) := ⟨by linarith only [h'], by linarith only [h'']⟩
      linarith only [hb ht hu h₃, hc₁, hc₂, hc₄]
    · have hu : t ∈ pathNear (3/4) := ⟨by linarith only [h''], by linarith only [hpp.2]⟩
      linarith only [hb ht hu h₄, hc₁, hc₂, hc₃]
  have heq : deriv (q.test B F) =ᵐ[volume.restrict (Ioo (-1:ℝ) 1)] D :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => (ha t ht).deriv
  have hconst : IntegrableOn (fun _ : ℝ => K) (Ioo (-1:ℝ) 1) volume :=
    (continuous_const.integrableOn_Icc :
      IntegrableOn (fun _ : ℝ => K) (Icc (-1:ℝ) 1) volume).mono_set Ioo_subset_Icc_self
  have hi : IntegrableOn D (Ioo (-1:ℝ) 1) volume := by
    refine hconst.mono' ((measurable_deriv _).aestronglyMeasurable.congr heq) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs]
    exact hK t ht
  have hint : IntervalIntegrable D volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hi
  exact ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont ha hint⟩

theorem ScorePath.Regular.test_integral_deriv {I J : Type} [Fintype I]
    {q : ScorePath} (hq : q.Regular) (B : J → I → ℝ)
    {F G : ℝ → (J → ℝ) → ℝ} {D : ℝ → ℝ}
    (hF : ∀ a ∈ pathInterval, BoundedPath a F (G a))
    (hD : ∀ a ∈ pathInterval, HasDerivWithinAt (q.test B F) (D a) pathInterval a) :
    (∫ a in (-1:ℝ)..1, D a) = q.test B F 1-q.test B F (-1) :=
  (hq.test_integral_deriv_with_integrability B hF hD).2

end
end V8.RealModel
