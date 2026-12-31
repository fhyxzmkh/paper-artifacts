import V8Math.WorstOpeningKernel

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace V8.RealModel.WorstOpening
noncomputable section

private theorem Ratio.segment {f g : ℝ → ℝ} (hf : Ratio f) (hg : Ratio g) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : Ratio (fun x ↦ f x + t * (g x - f x)) := by
  refine ⟨hf.measurable.add (measurable_const.mul (hg.measurable.sub hf.measurable)), ?_, ?_⟩
  · intro x
    have hfx := hf.bounds x
    have hgx := hg.bounds x
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hfx.1),
        mul_nonneg ht₀ (sub_nonneg.mpr hgx.1)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hfx.2),
        mul_nonneg ht₀ (sub_nonneg.mpr hgx.2)]
  · change (∫ x, f x+t*(g-f) x ∂G)=1
    rw [integral_add hf.integrable ((hg.integrable.sub hf.integrable).const_mul t),
      integral_const_mul]
    change (∫ x, f x ∂G) + t*(∫ x, g x-f x ∂G) = 1
    rw [integral_sub hg.integrable hf.integrable, hf.mass, hg.mass]
    ring

private theorem kernel_segment {f g : ℝ → ℝ} (hf : Ratio f) (hg : Ratio g) (c t : ℝ) :
    let d := fun x ↦ g x - f x
    let v := fun x ↦ f x + t * d x
    kernel c v v = kernel c f f + 2 * t * kernel c d f + t ^ 2 * kernel c d d := by
  intro d v
  have md : Measurable d := hg.measurable.sub hf.measurable
  have bd (x : ℝ) : ‖d x‖ ≤ 3 :=
    (norm_sub_le _ _).trans (by linarith only [ratio_norm hg x, ratio_norm hf x])
  have iff := (bounded_prod_integrable hf.measurable hf.measurable (ratio_norm hf)
    (ratio_norm hf)).integrableOn (s := closedEvent c)
  have ifd := (bounded_prod_integrable hf.measurable md (ratio_norm hf) bd).integrableOn
    (s := closedEvent c)
  have idf := (bounded_prod_integrable md hf.measurable bd (ratio_norm hf)).integrableOn
    (s := closedEvent c)
  have idd := (bounded_prod_integrable md md bd bd).integrableOn (s := closedEvent c)
  calc
    kernel c v v =
      ∫ xy in closedEvent c, f xy.1*f xy.2 + t*(f xy.1*d xy.2) + t*(d xy.1*f xy.2) +
        t^2*(d xy.1*d xy.2) ∂(G.prod G) := by
      apply setIntegral_congr_fun (closedEvent_closed c).measurableSet
      intro xy _
      change v xy.1 * v xy.2 = _
      dsimp [v]
      ring
    _ = _ := by
      have he₁ := integral_add ((iff.add (ifd.const_mul t)).add (idf.const_mul t)) (idd.const_mul (t^2))
      have he₂ := integral_add (iff.add (ifd.const_mul t)) (idf.const_mul t)
      have he₃ := integral_add iff (ifd.const_mul t)
      simp only [Pi.add_apply] at he₁ he₂
      rw [he₁,he₂,he₃,integral_const_mul,integral_const_mul,integral_const_mul]
      change kernel c f f + t * kernel c f d + t * kernel c d f + t^2 * kernel c d d = _
      rw [kernel_comm c f d]
      ring

theorem closedCost_first_variation {f : ℝ → ℝ} {c : ℝ} (hf : Ratio f)
    (hmin : IsMinOn (closedCost c) laws hf.toLaw) {g : ℝ → ℝ} (hg : Ratio g) :
    0 ≤ ∫ x, (g x - f x) * window c (ratioLaw f) x ∂G := by
  let d := fun x ↦ g x - f x
  let A := kernel c d f
  let B := kernel c d d
  have md : Measurable d := hg.measurable.sub hf.measurable
  have bd (x : ℝ) : ‖d x‖ ≤ 3 :=
    (norm_sub_le _ _).trans (by linarith only [ratio_norm hg x, ratio_norm hf x])
  change 0 ≤ ∫ x, d x * window c (ratioLaw f) x ∂G
  rw [← kernel_window c md bd hf]
  change 0 ≤ A
  by_contra! hA
  let t := min 1 (-A / (1 + |B|))
  have hden : 0 < 1 + |B| := by positivity
  have ht : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hA) hden)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htt : t * (1 + |B|) ≤ -A := (le_div_iff₀ hden).mp (min_le_right _ _)
  have hB : t * B ≤ -A := (mul_le_mul_of_nonneg_left (by
    linarith only [le_abs_self B]) ht.le).trans htt
  have hv := hf.segment hg ht.le ht₁
  have hcost : closedCost c hf.toLaw ≤ closedCost c hv.toLaw := hmin hv.mem_laws
  rw [hf.closedCost_eq, hv.closedCost_eq, kernel_segment hf hg] at hcost
  have hneg : t * (2 * A + t * B) < 0 :=
    mul_neg_of_pos_of_neg ht (by linarith only [hA,hB])
  change kernel c f f ≤ kernel c f f + 2 * t * A + t ^ 2 * B at hcost
  nlinarith only [hcost,hneg]

theorem gaussian_window_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 < window c G x := by
  unfold window
  rw [Measure.real_def]
  apply ENNReal.toReal_pos
  · intro h
    have hv := (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero) h
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hv
    linarith only [hv,hc]
  · exact measure_ne_top _ _

theorem Ratio.window_pos {f : ℝ → ℝ} (hf : Ratio f) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    0 < window c (ratioLaw f) x := by
  have h := (band_event (le_refl (1 / 2 : ℝ)) (WorstOpening.mem_laws.mp hf.mem_laws)
    (measurableSet_Icc (a := x-c) (b := x+c))).1
  change (1-1/2) * window c G x ≤ window c (ratioLaw f) x at h
  linarith only [h, gaussian_window_pos hc x]

theorem closedCost_median {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : Ratio f)
    (hmin : IsMinOn (closedCost c) laws hf.toLaw) :
    ∃ m > 0, ∀ᵐ x ∂G,
      (m < window c (ratioLaw f) x → f x = 1/2) ∧
      (window c (ratioLaw f) x < m → f x = 3/2) := by
  let p := ratioLaw f
  let H := window c p
  let _ : IsProbabilityMeasure p := hf.probability
  have mH : Measurable H := window_measurable c p
  have bH (x : ℝ) : H x ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨m, u, mu, bu, umass, us⟩ := median_dual G mH bH
  have utoLow {x : ℝ} (h : m < H x) : u x = 1 := by
    have he := us x
    rw [abs_of_pos (sub_pos.mpr h)] at he
    exact (mul_right_cancel₀ (sub_ne_zero.mpr h.ne') (by simpa using he : u x * (H x-m) = 1 * (H x-m)))
  have utoHigh {x : ℝ} (h : H x < m) : u x = -1 := by
    have he := us x
    rw [abs_of_neg (sub_neg.mpr h)] at he
    exact (mul_right_cancel₀ (sub_ne_zero.mpr h.ne) (by simpa using he : u x * (H x-m) = -1 * (H x-m)))
  have hm : 0 < m := by
    by_contra! hm
    have he : u = fun _ ↦ 1 := funext fun x ↦ utoLow (hm.trans_lt (hf.window_pos hc x))
    rw [he, integral_const, probReal_univ, one_smul] at umass
    norm_num at umass
  let g (x : ℝ) : ℝ := 1-u x/2
  have gu : Integrable u G := Integrable.of_bound mu.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using bu x)
  have hg : Ratio g := by
    refine ⟨measurable_const.sub (mu.div_const _), ?_, ?_⟩
    · intro x
      have h := abs_le.mp (bu x)
      constructor <;> dsimp [g] <;> linarith only [h.1,h.2]
    · unfold g
      rw [integral_sub (integrable_const _) (gu.div_const _), integral_const,
        probReal_univ, one_smul, integral_div, umass]
      ring
  let k (x : ℝ) := (f x-g x)*(H x-m)
  have hk0 (x : ℝ) : 0 ≤ k x := by
    rcases lt_trichotomy m (H x) with h | h | h
    · have he : g x = 1/2 := by norm_num [g,utoLow h]
      change 0 ≤ (f x-g x)*(H x-m)
      rw [he]
      exact mul_nonneg (sub_nonneg.mpr (hf.bounds x).1) (sub_nonneg.mpr h.le)
    · simp [k,h]
    · have he : g x = 3/2 := by norm_num [g,utoHigh h]
      change 0 ≤ (f x-g x)*(H x-m)
      rw [he]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf.bounds x).2)
        (sub_nonpos.mpr h.le)
  have hd (x : ℝ) : ‖f x-g x‖ ≤ 3 :=
    (norm_sub_le _ _).trans (by linarith only [ratio_norm hg x, ratio_norm hf x])
  have hbound (x : ℝ) : ‖H x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (bH x).1]
    exact (bH x).2
  have hi₁ : Integrable (fun x ↦ (f x-g x)*H x) G := by
    apply Integrable.of_bound ((hf.measurable.sub hg.measurable).mul mH).aestronglyMeasurable 3
    exact ae_of_all _ fun x ↦ by
      change ‖(f x-g x)*H x‖ ≤ 3
      rw [norm_mul]
      exact (mul_le_mul (hd x) (hbound x) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hi₂ : Integrable (fun x ↦ (f x-g x)*m) G :=
    (hf.integrable.sub hg.integrable).mul_const _
  have hke : k = (fun x ↦ (f x-g x)*H x - (f x-g x)*m) := by funext x; unfold k; ring
  have hki : Integrable k G := by
    rw [hke]
    exact hi₁.sub hi₂
  have hkl : (∫ x, k x ∂G) ≤ 0 := by
    rw [hke, integral_sub hi₁ hi₂, integral_mul_const, integral_sub hf.integrable hg.integrable,
      hf.mass, hg.mass, sub_self, zero_mul, sub_zero]
    have hv := closedCost_first_variation hf hmin hg
    have he : (fun x ↦ (f x-g x)*H x) = (fun x ↦ -((g x-f x)*H x)) := by
      funext x
      ring
    rw [he, integral_neg]
    exact neg_nonpos.mpr hv
  have haz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hk0) hki).mp
    (le_antisymm hkl (integral_nonneg hk0))
  refine ⟨m, hm, ?_⟩
  filter_upwards [haz] with x hx
  have hh : (f x-g x)*(H x-m)=0 := hx
  constructor
  · intro ht
    have hs := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr ht.ne')
    calc
      f x = g x := sub_eq_zero.mp hs
      _ = _ := by norm_num [g,utoLow ht]
  · intro ht
    have hs := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr ht.ne)
    calc
      f x = g x := sub_eq_zero.mp hs
      _ = _ := by norm_num [g,utoHigh ht]

end
end V8.RealModel.WorstOpening
