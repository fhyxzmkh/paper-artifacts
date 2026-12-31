import V8Math.WorstOpeningCompact
import V8Math.Median
import Mathlib.MeasureTheory.Integral.Prod

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace V8.RealModel.WorstOpening
noncomputable section

def ratioLaw (g : ℝ → ℝ) : Measure ℝ := G.withDensity (fun x ↦ ENNReal.ofReal (g x))

structure Ratio (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  bounds : ∀ x, g x ∈ Icc (1 / 2 : ℝ) (3 / 2)
  mass : (∫ x, g x ∂G) = 1

private theorem integrable_of_ratio_bounds {g : ℝ → ℝ} (hm : Measurable g)
    (hb : ∀ x, g x ∈ Icc (1 / 2 : ℝ) (3 / 2)) : Integrable g G := by
  apply Integrable.of_bound hm.aestronglyMeasurable (3 / 2)
  exact ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hb x).1])]
    exact (hb x).2

theorem Ratio.integrable {g : ℝ → ℝ} (h : Ratio g) : Integrable g G :=
  integrable_of_ratio_bounds h.measurable h.bounds

theorem Ratio.probability {g : ℝ → ℝ} (h : Ratio g) : IsProbabilityMeasure (ratioLaw g) := by
  apply isProbabilityMeasure_iff.mpr
  rw [ratioLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable
      (ae_of_all _ fun x ↦ by
        change 0 ≤ g x
        linarith [(h.bounds x).1]), h.mass]
  norm_num

def Ratio.toLaw {g : ℝ → ℝ} (h : Ratio g) : ProbabilityMeasure ℝ :=
  ⟨ratioLaw g, h.probability⟩

theorem Ratio.mem_laws {g : ℝ → ℝ} (h : Ratio g) : h.toLaw ∈ laws := by
  refine WorstOpening.mem_laws.mpr ⟨h.probability, g, h.measurable, ae_of_all _ ?_, rfl⟩
  intro x
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, show (1:ℝ)+1/2 = 3/2 by norm_num]
  exact h.bounds x

theorem law_has_ratio {P : ProbabilityMeasure ℝ} (hP : P ∈ laws) :
    ∃ g : ℝ → ℝ, ∃ h : Ratio g, h.toLaw = P := by
  obtain ⟨_, f, hf, hb, hμ⟩ := mem_laws.mp hP
  let g := fun x ↦ max (1 / 2 : ℝ) (min (3 / 2) (f x))
  have hg : Measurable g := measurable_const.max (measurable_const.min hf)
  have hgb (x : ℝ) : g x ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have he : g =ᵐ[G] f := by
    filter_upwards [hb] with x hx
    have hlo : (1 / 2 : ℝ) ≤ f x := by linarith [hx.1]
    have hup : f x ≤ (3 / 2 : ℝ) := by linarith [hx.2]
    change max (1/2:ℝ) (min (3/2) (f x)) = f x
    rw [min_eq_right hup,max_eq_right hlo]
  have hgp : ratioLaw g = (P : Measure ℝ) := by
    rw [hμ, ratioLaw]
    exact withDensity_congr_ae (he.fun_comp ENNReal.ofReal)
  have hmass : (∫ x, g x ∂G) = 1 := by
    have hi := integrable_of_ratio_bounds hg hgb
    have hn : 0 ≤ᵐ[G] g := ae_of_all _ fun x ↦ by
      change 0 ≤ g x
      linarith [(hgb x).1]
    have h : (ratioLaw g) univ = 1 := by simp [hgp]
    rw [ratioLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hn] at h
    have hh := congrArg ENNReal.toReal h
    simpa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)] using hh
  refine ⟨g, ⟨hg, hgb, hmass⟩, ?_⟩
  exact Subtype.ext hgp

def kernel (c : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ xy in closedEvent c, f xy.1 * g xy.2 ∂(G.prod G)

theorem bounded_prod_integrable {f g : ℝ → ℝ} {A B : ℝ}
    (mf : Measurable f) (mg : Measurable g)
    (bf : ∀ x, ‖f x‖ ≤ A) (bg : ∀ x, ‖g x‖ ≤ B) :
    Integrable (fun xy : ℝ × ℝ ↦ f xy.1 * g xy.2) (G.prod G) := by
  apply Integrable.of_bound ((mf.comp measurable_fst).mul (mg.comp measurable_snd)).aestronglyMeasurable (A * B)
  exact ae_of_all _ fun x ↦ by
    change ‖f x.1 * g x.2‖ ≤ A * B
    rw [norm_mul]
    exact mul_le_mul (bf _) (bg _) (norm_nonneg _) ((norm_nonneg _).trans (bf 0))

theorem ratio_norm {g : ℝ → ℝ} (h : Ratio g) (x : ℝ) : ‖g x‖ ≤ 3 / 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(h.bounds x).1])]
  exact (h.bounds x).2

theorem Ratio.closedCost_eq {g : ℝ → ℝ} (h : Ratio g) (c : ℝ) :
    closedCost c h.toLaw = kernel c g g := by
  let C := closedEvent c
  have mC := (closedEvent_closed c).measurableSet
  have h₀ (x : ℝ) : 0 ≤ g x := by linarith [(h.bounds x).1]
  have hi := bounded_prod_integrable h.measurable h.measurable (ratio_norm h) (ratio_norm h)
  change ((ratioLaw g).prod (ratioLaw g)).real C = _
  rw [Measure.real_def, ratioLaw, prod_withDensity h.measurable.ennreal_ofReal
    h.measurable.ennreal_ofReal, withDensity_apply _ mC]
  simp_rw [← ENNReal.ofReal_mul (h₀ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ fun xy ↦ mul_nonneg (h₀ xy.1) (h₀ xy.2))]
  exact ENNReal.toReal_ofReal (integral_nonneg fun xy ↦ mul_nonneg (h₀ xy.1) (h₀ xy.2))

theorem kernel_comm (c : ℝ) (f g : ℝ → ℝ) : kernel c f g = kernel c g f := by
  let F := (closedEvent c).indicator (fun xy : ℝ × ℝ ↦ f xy.1 * g xy.2)
  have he (xy : ℝ × ℝ) : F xy.swap =
      (closedEvent c).indicator (fun z : ℝ × ℝ ↦ g z.1 * f z.2) xy := by
    have hs : xy.swap ∈ closedEvent c ↔ xy ∈ closedEvent c := by
      change |xy.2 - xy.1| ≤ c ↔ |xy.1 - xy.2| ≤ c
      rw [abs_sub_comm]
    dsimp only [F]
    by_cases hx : xy ∈ closedEvent c
    · rw [indicator_of_mem (hs.mpr hx), indicator_of_mem hx]
      exact mul_comm _ _
    · have hswap : xy.swap ∉ closedEvent c := fun h ↦ hx (hs.mp h)
      rw [indicator_of_notMem hswap, indicator_of_notMem hx]
  unfold kernel
  rw [← integral_indicator (closedEvent_closed c).measurableSet,
    ← integral_indicator (closedEvent_closed c).measurableSet, ← integral_prod_swap]
  exact integral_congr_ae (ae_of_all _ he)

def window (c : ℝ) (p : Measure ℝ) (x : ℝ) := p.real (Icc (x - c) (x + c))

private theorem section_closed_event (c x : ℝ) :
    (fun y : ℝ ↦ (x, y)) ⁻¹' closedEvent c = Icc (x - c) (x + c) := by
  ext y
  change |x - y| ≤ c ↔ x - c ≤ y ∧ y ≤ x + c
  rw [abs_le]
  constructor
  · rintro ⟨ha, hb⟩
    constructor <;> linarith
  · rintro ⟨ha, hb⟩
    constructor <;> linarith

theorem window_measurable (c : ℝ) (p : Measure ℝ) [SFinite p] :
    Measurable (window c p) := by
  let F := (closedEvent c).indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞))
  have hmF : Measurable F := measurable_const.indicator (closedEvent_closed c).measurableSet
  have hm := (hmF.lintegral_prod_right' (ν := p)).ennreal_toReal
  convert hm using 1
  funext x
  have e (y : ℝ) : F (x, y) = (Icc (x-c) (x+c)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := by
    have h : (x,y) ∈ closedEvent c ↔ y ∈ Icc (x-c) (x+c) := by
      rw [← section_closed_event]; rfl
    by_cases hy : y ∈ Icc (x-c) (x+c)
    · simp [F, indicator_of_mem, h.mpr hy, hy]
    · have hxy : (x,y) ∉ closedEvent c := fun k ↦ hy (h.mp k)
      simp [F,hxy,hy]
  simp_rw [e]
  change window c p x = (∫⁻ y, (Icc (x-c) (x+c)).indicator (1 : ℝ → ℝ≥0∞) y ∂p).toReal
  rw [lintegral_indicator_one measurableSet_Icc]
  rfl

theorem Ratio.window_eq {g : ℝ → ℝ} (h : Ratio g) (c x : ℝ) :
    window c (ratioLaw g) x = ∫ y in Icc (x - c) (x + c), g y ∂G := by
  have hn : 0 ≤ᵐ[G.restrict (Icc (x - c) (x + c))] g := ae_of_all _ fun y ↦ by
    change 0 ≤ g y
    linarith [(h.bounds y).1]
  rw [window, ratioLaw, Measure.real_def, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable.integrableOn hn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]

theorem kernel_window (c : ℝ) {f g : ℝ → ℝ} {A : ℝ} (mf : Measurable f)
    (bf : ∀ x, ‖f x‖ ≤ A) (hg : Ratio g) :
    kernel c f g = ∫ x, f x * window c (ratioLaw g) x ∂G := by
  have mC := (closedEvent_closed c).measurableSet
  rw [kernel, ← integral_indicator mC, integral_prod _
    ((bounded_prod_integrable mf hg.measurable bf (ratio_norm hg)).indicator mC)]
  congr 1
  funext x
  have he (y : ℝ) :
      (closedEvent c).indicator (fun xy : ℝ × ℝ ↦ f xy.1 * g xy.2) (x, y) =
        f x * (Icc (x - c) (x + c)).indicator g y := by
    have h : (x,y) ∈ closedEvent c ↔ y ∈ Icc (x-c) (x+c) := by
      rw [← section_closed_event]; rfl
    by_cases hy : y ∈ Icc (x-c) (x+c)
    · simp [indicator_of_mem, h.mpr hy, hy]
    · have hxy : (x,y) ∉ closedEvent c := fun k ↦ hy (h.mp k)
      simp [hxy,hy]
  simp_rw [he]
  rw [integral_const_mul, integral_indicator measurableSet_Icc, hg.window_eq]

end
end V8.RealModel.WorstOpening
