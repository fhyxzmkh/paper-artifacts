import ProbeNet
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open Real MeasureTheory Set
open scoped Classical
namespace Polar
noncomputable section
variable {T : Type*} [LinearOrder T]

/-- The sign of one potential simultaneously saturates every matched
pair of monotone quantiles, including repeated values. -/
theorem monotone_witness {a b : T → ℝ} (ha : Monotone a) (hb : Monotone b) :
    ∃ f : Probe, ∀ t, f.f (a t) - f.f (b t) = |a t-b t| := by
  let U := ⋃ t, Ioo (b t) (a t)
  have hu : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  let g := fun x => if x ∈ U then (1:ℝ) else -1
  have mg : Measurable g := Measurable.ite hu.measurableSet measurable_const measurable_const
  have bg (x) : ‖g x‖ ≤ 1 := by unfold g;split <;> norm_num
  have hi (x y : ℝ) : IntervalIntegrable g volume x y := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (by simp : volume (uIoc x y) ≠ ⊤)).mono'
      mg.aestronglyMeasurable (ae_of_all _ bg)
  let p := fun x => ∫ s in (0:ℝ)..x, g s
  have e (x y : ℝ) : p x - p y = ∫ s in y..x, g s := by
    unfold p
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hi 0 y) (hi y x)]
  have lip (x y : ℝ) : |p x-p y| ≤ |x-y| := by
    rw [e,← Real.norm_eq_abs]
    simpa only [one_mul] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=y) (b:=x) (fun u _ => bg u)
  refine ⟨⟨p,by simp [p],lip⟩,fun t => ?_⟩
  change p (a t)-p (b t) = _
  rw [e]
  rcases le_total (b t) (a t) with h|h
  · have he : EqOn g (fun _ => (1:ℝ)) (Ioo (b t) (a t)) :=
      fun x hx => ite_eq_left (show x ∈ U from mem_iUnion.mpr ⟨t,hx⟩)
    rw [intervalIntegral.integral_congr_Ioo_of_le h he,intervalIntegral.integral_const,
      smul_eq_mul,mul_one,abs_of_nonneg (sub_nonneg.mpr h)]
  · have he : EqOn g (fun _ => (-1:ℝ)) (Ioo (a t) (b t)) := by
      intro x hx
      refine ite_eq_right ?_
      intro hx'
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx'
      rcases le_total s t with hst|hst
      · exact (not_lt_of_ge (ha hst)) (hx.1.trans hs.2)
      · exact (not_lt_of_ge (hb hst)) (hs.1.trans hx.2)
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_congr_Ioo_of_le h he,
      intervalIntegral.integral_const,smul_eq_mul,abs_of_nonpos (sub_nonpos.mpr h)]
    ring

variable [MeasurableSpace T] {ν : Measure T}

omit [LinearOrder T] in
lemma probe_integrable (f : Probe) {a : T → ℝ} (ha : Integrable a ν) :
    Integrable (fun t => f.f (a t)) ν := by
  refine ha.norm.mono' ((probe_cont f).measurable.comp_aemeasurable
    ha.aemeasurable).aestronglyMeasurable ?_
  filter_upwards with t
  simpa [f.base,Real.norm_eq_abs] using f.lip (a t) 0

theorem dual_quantile_iff {a b : T → ℝ} (ha : Monotone a) (hb : Monotone b)
    (ia : Integrable a ν) (ib : Integrable b ν) (ε : ℝ) :
    (∀ f : Probe, |(∫ t, f.f (a t) ∂ν) - ∫ t, f.f (b t) ∂ν| ≤ ε) ↔
      (∫ t, |a t - b t| ∂ν) ≤ ε := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := monotone_witness ha hb
    have h' := (le_abs_self _).trans (h f)
    rw [← integral_sub (probe_integrable f ia) (probe_integrable f ib)] at h'
    simp_rw [hf] at h'
    exact h'
  · intro h f
    rw [← integral_sub (probe_integrable f ia) (probe_integrable f ib),← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply le_trans _ h
    exact integral_mono (((probe_integrable f ia).sub (probe_integrable f ib)).norm)
      (ia.sub ib).abs (fun t => f.lip _ _)

end
end Polar

#print axioms Polar.monotone_witness
#print axioms Polar.probe_integrable
#print axioms Polar.dual_quantile_iff
